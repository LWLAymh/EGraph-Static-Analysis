package pku;

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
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
import java.util.ArrayDeque;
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
    // 同一个循环在不同调用中可能保留不同的出口值。键使用不可变调用历史，
    // 同一上下文在工作列表中重访时始终复用原符号。
    record Exit(Map<Var, Id> basis, Map<Var, Id> visible) {}
    private final Map<List<Invoke>, Exit> exits = new HashMap<>();
    private final Set<Var> modified = new HashSet<>();
    private final Map<String, Var> headerVars = new HashMap<>();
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
            if (stmt.getIndex() >= hint.header && stmt.getIndex() < hint.exit) {
                if (t >= 0 && t < hint.header) {
                    throw new IllegalArgumentException("re-entered loop");
                }
                if (stmt.getDef().orElse(null) instanceof Var v) hint.modified.add(v);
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
        return headerVars.computeIfAbsent(name, key -> {
            Var v = realLocal(ir, key);
            if (!definedOnEntry(ir, v)) {
                throw new IllegalArgumentException("not a loop entry variable " + key);
            }
            return v;
        });
    }

    // 从入口沿尚未定义 v 的路径搜索。如果能直接到达循环头，则 v 不能
    // 用于初值、更新或不变量。跳过循环的路径不需要满足这个条件。
    private boolean definedOnEntry(IR ir, Var v) {
        if (ir.getParams().contains(v)) return true;
        Set<Integer> visited = new HashSet<>();
        var pending = new ArrayDeque<Integer>();
        pending.add(0);
        boolean found = false;
        while (!pending.isEmpty()) {
            int pc = pending.remove();
            if (pc == header) return false;
            if (pc > header || !visited.add(pc)) continue;
            Stmt stmt = ir.getStmt(pc);
            if (stmt.getDef().orElse(null) == v) {
                found = true;
                continue;
            }
            int jump = target(stmt);
            if (jump >= 0) pending.add(jump);
            if (stmt.canFallThrough()) pending.add(pc + 1);
        }
        return found;
    }

    private Var lookup(IR ir, String name) {
        Var variable = ghosts.get(name);
        if (variable == null) variable = headerLocal(ir, name);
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
        if (!equations.isEmpty()) exit(graph, List.of());
    }

    Exit exit(IntEGraph graph, List<Invoke> calls) {
        return exits.computeIfAbsent(calls, unused -> {
            Map<Var, Id> basis = new HashMap<>();
            bind(graph, basis);
            var visible = new HashMap<>(basis);
            ghosts.hide(visible);
            return new Exit(basis, visible);
        });
    }

    boolean isModified(Var v) {
        return modified.contains(v);
    }

    // 仅在当前边上代入已知值，不能把路径条件 union 到共享图。
    Map<Var, Id> exitTerms(Exit exit, IntEGraph graph, Function<Var, Id> read) {
        var exitTerms = exit.visible();
        var exitBasis = exit.basis();
        Map<Var, Id> local = new HashMap<>();
        for (Var v : exitTerms.keySet()) {
            if (isModified(v)) continue;
            Id known = read.apply(v);
            if (known != null) local.put(v, known);
        }
        if (local.isEmpty()) return exitTerms;

        // 例如 n == saved 且 x == saved。把 n 的入口项同时代入 saved
        // 和 x，即使定义的书写方向与所需的代入方向相反，也不丢失该别名。
        for (Var anchor : variables) {
            if (!exitTerms.containsKey(anchor) || isModified(anchor) || !local.containsKey(anchor)) continue;
            Id basis = exitBasis.get(anchor);
            for (Var v : variables) {
                if (IntEGraph.same(basis, exitBasis.get(v))) local.putIfAbsent(v, local.get(anchor));
            }
        }
        Set<Var> pending = new HashSet<>();
        Function<Var, Id> resolve = new Function<>() {
            public Id apply(Var v) {
                if (local.containsKey(v)) return local.get(v);
                Id fallback = exitBasis.get(v);
                Expr definition = definitions.get(v);
                if (fallback.exactConstant() != null || definition == null || !pending.add(v)) return fallback;
                try {
                    Id term = definition.eval(graph, this);
                    local.put(v, term);
                    return term;
                } finally {
                    pending.remove(v);
                }
            }
        };
        Map<Var, Id> result = new HashMap<>();
        try {
            for (Var v : exitTerms.keySet()) result.put(v, resolve.apply(v));
        } catch (IllegalArgumentException budget) {
            // 不再有空间构造代入项。未修改的变量仍保留调用方已知的值。
            result.putAll(exitTerms);
            for (Var v : exitTerms.keySet()) {
                if (!isModified(v) && local.containsKey(v)) result.put(v, local.get(v));
            }
        }
        return result;
    }
}
