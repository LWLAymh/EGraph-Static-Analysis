package pku;

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.type.IntType;
import pku.Expr.BinaryExpr;
import pku.Expr.Parser;
import pku.Expr.Variable;
import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.TreeSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.regex.Pattern;

/** One loop header. Exit identities refer only to fresh symbols bound on its normal exit. */
final class LoopHint {
    final int header;
    final int exit;
    final int line;
    record Equation(Expr left, Expr right, String text) {}
    final List<Equation> equations = new ArrayList<>();
    private final Map<Var, Expr> definitions = new LinkedHashMap<>();
    String counterText;
    final Set<Var> variables = new LinkedHashSet<>();
    private final Map<Var, Id> exitTerms = new HashMap<>();
    final GhostVariables ghosts = new GhostVariables();
    Var counter;
    final Set<Integer> values = new TreeSet<>();

    record Partition(int header, int value) {}

    LoopHint(If guard) {
        header = guard.getIndex();
        exit = guard.getTarget().getIndex();
        line = guard.getLineNumber();
    }

    static int target(Stmt stmt) {
        if (stmt instanceof Goto jump) return jump.getTarget().getIndex();
        if (stmt instanceof If branch) return branch.getTarget().getIndex();
        return -1;
    }

    // javac -g retains line numbers and local names. Only accept an unambiguous
    // forward exit guard targeted by a backedge on the annotated source line.
    static LoopHint locate(IR ir, int line) {
        if (!ir.getExceptionEntries().isEmpty()) throw new IllegalArgumentException("exception handler");
        Set<If> guards = new HashSet<>();
        for (Stmt stmt : ir) {
            int t = target(stmt);
            if (t >= 0 && t < stmt.getIndex() && ir.getStmt(t) instanceof If guard
                    && guard.getLineNumber() == line && target(guard) > stmt.getIndex()) {
                guards.add(guard);
            }
        }
        if (guards.size() != 1) throw new IllegalArgumentException("no unique loop guard");
        LoopHint hint = new LoopHint(guards.iterator().next());
        for (Stmt stmt : ir) {
            int t = target(stmt);
            if (stmt instanceof pascal.taie.ir.stmt.SwitchStmt) {
                throw new IllegalArgumentException("unsupported switch");
            }
            if (t > hint.header && t < hint.exit && stmt.getIndex() < hint.header) {
                throw new IllegalArgumentException("non-header entry");
            }
            if (t >= 0 && t < hint.exit && stmt.getIndex() >= hint.exit) {
                throw new IllegalArgumentException("nested or re-entered loop");
            }
        }
        return hint;
    }

    static Map<Integer, LoopHint> load(IR ir, IntEGraph graph) {
        String mode = System.getProperty("pku.loops", "off");
        if (mode.equals("off")) return Map.of();
        if (mode.equals("infer")) return LoopInference.infer(ir, graph);
        if (!mode.equals("assume") && !mode.equals("verify")) throw new IllegalArgumentException("invalid loop mode");
        Map<Integer, List<String>> groups = new LinkedHashMap<>();
        try {
            for (String item : Files.readAllLines(Path.of(System.getProperty("pku.hints")))) {
                if (item.isBlank() || item.strip().startsWith("#")) continue;
                String[] pair = item.split(":", 2);
                if (pair.length != 2) throw new IllegalArgumentException("expected line: invariant");
                groups.computeIfAbsent(Integer.parseInt(pair[0].trim()), k -> new ArrayList<>())
                        .add(pair[1].trim());
            }
        } catch (IOException e) {
            throw new IllegalArgumentException("cannot read loop annotations", e);
        }
        Map<Integer, LoopHint> accepted = new HashMap<>();
        for (var group : groups.entrySet()) {
            int line = group.getKey();
            try {
                var hint = locate(ir, line);
                var clauses = hint.ghosts.parse(ir, group.getValue(), name -> hint.headerLocal(ir, name));
                for (String text : clauses) hint.parse(ir, text);
                // Ghost updates must always be verified, even if plain annotations are trusted.
                boolean verify = mode.equals("verify") || !hint.ghosts.isEmpty();
                if (!verify && hint.counter == null) hint.bind(new IntEGraph(), new HashMap<>());
                String status = verify ? new InvariantVerifier(ir, hint).verify() : "ASSUMED";
                if (!status.equals("ASSUMED") && !status.equals("VERIFIED")) {
                    System.out.println("INVARIANT " + line + " " + status);
                    continue;
                }
                hint.prepareExit(graph);
                System.out.println("INVARIANT " + line + " " + status);
                accepted.put(hint.header, hint);
            } catch (IllegalArgumentException e) {
                System.out.println("INVARIANT " + line + " UNKNOWN " + e.getMessage());
            }
        }
        return accepted;
    }

    private static Var realLocal(IR ir, String name) {
        var vars = ir.getVars().stream().filter(v -> v.getName().equals(name)
                && v.getType() instanceof IntType && !v.isConst()).toList();
        if (vars.size() != 1) throw new IllegalArgumentException("ambiguous or missing int " + name);
        return vars.get(0);
    }

    // 初始化和更新中的真实局部量只参与求值，不能仅因被引用就覆盖出口绑定。
    private Var headerLocal(IR ir, String name) {
        Var v = realLocal(ir, name);
        if (!ir.getParams().contains(v) && ir.getStmts().subList(0, header).stream()
                .noneMatch(stmt -> stmt.getDef().orElse(null) == v)) {
            throw new IllegalArgumentException("not a loop entry variable " + name);
        }
        return v;
    }

    private Var lookup(IR ir, String name) {
        Var variable = ghosts.get(name);
        if (variable == null) variable = realLocal(ir, name);
        variables.add(variable);
        return variable;
    }

    void parse(IR ir, String text) {
        var finite = Pattern.compile("(\\w+)\\s+in\\s*\\{([^}]+)}").matcher(text);
        if (finite.matches()) {
            if (!ghosts.isEmpty()) throw new IllegalArgumentException("ghost requires equality invariants");
            if (counter != null || !equations.isEmpty()) throw new IllegalArgumentException("mixed domains");
            counter = lookup(ir, finite.group(1));
            counterText = text;
            for (String number : finite.group(2).split(",", -1)) values.add(Integer.parseInt(number.trim()));
            if (values.size() > 16) throw new IllegalArgumentException("partition limit");
            return;
        }
        String[] sides = text.split("==", -1);
        if (sides.length != 2 || counter != null || text.length() > 256) {
            throw new IllegalArgumentException("expected polynomial equality");
        }
        Expr left = new Parser(name -> lookup(ir, name), sides[0]).parse();
        Expr right = new Parser(name -> lookup(ir, name), sides[1]).parse();
        Expr originalLeft = left, originalRight = right;
        // 优先保留能直接代入的表示（a+b == 0 可写成 a == 0-b）。
        // 移项只用加减，乘法两侧都保留，不能在 Java int 上随便约分。
        while (left instanceof BinaryExpr b && b.op() != Op.MUL) {
            right = new BinaryExpr(b.op() == Op.ADD ? Op.SUB : Op.ADD, right, b.right());
            left = b.left();
        }
        if (left instanceof Variable v) {
            definitions.putIfAbsent(v.var(), right);
            equations.add(new Equation(left, right, text));
        } else {
            equations.add(new Equation(originalLeft, originalRight, text));
        }
    }

    // 入口验证不调用 bind。归纳假设和出口各用一组独立的新符号。
    // 可直接代入的定义是优化，不是语法限制。循环依赖用新符号打断，
    // 后面仍然把所有等式加入图中，不能因为挑了一条定义就丢掉其他约束。
    void bind(IntEGraph graph, Map<Var, Id> terms) {
        var pending = new HashSet<Var>();
        Function<Var, Id> resolve = new Function<>() {
            public Id apply(Var v) {
                if (terms.containsKey(v)) return terms.get(v);
                Expr e = definitions.get(v);
                if (e == null || !pending.add(v)) {
                    Id atom = graph.loopSymbol(v.getName() + "@head");
                    terms.put(v, atom);
                    return atom;
                }
                Id value = e.eval(graph, this);
                pending.remove(v);
                terms.putIfAbsent(v, value);
                return terms.get(v);
            }
        };
        for (Var var : variables) resolve.apply(var);
        for (Equation eq : equations) {
            Id left = eq.left.eval(graph, terms::get);
            Id right = eq.right.eval(graph, terms::get);
            graph.assumeEqual(left, right);
        }
    }

    void prepareExit(IntEGraph graph) {
        if (!equations.isEmpty()) bind(graph, exitTerms);
        ghosts.hide(exitTerms);
    }

    Map<Var, Id> exitTerms() {
        return exitTerms;
    }
}
