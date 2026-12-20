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

/** A group of facts at one main-method loop header. No assumptions go into global union-find. */
final class LoopHint {
    final int header;
    final int exit;
    final int line;
    final Map<Var, Expr> equations = new LinkedHashMap<>();
    final Map<Var, String> candidates = new LinkedHashMap<>();
    final Set<Var> variables = new LinkedHashSet<>();
    private final Map<Var, Id> exitTerms = new HashMap<>();
    Var counter;
    final Set<Integer> values = new TreeSet<>();

    record Partition(int header, int value) {}

    private LoopHint(If guard) {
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
    private static LoopHint locate(IR ir, int line) {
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
                for (String text : group.getValue()) hint.parse(ir, text);
                // Validate substitutions in isolation before using any global graph budget.
                hint.bind(new IntEGraph(), new HashMap<>());
                String status = mode.equals("verify")
                        ? new InvariantVerifier(ir, hint).verify() : "ASSUMED";
                if (!status.equals("ASSUMED") && !status.equals("VERIFIED")) {
                    System.out.println("INVARIANT " + line + " " + status);
                    continue;
                }
                if (hint.counter == null) hint.bind(graph, hint.exitTerms);
                System.out.println("INVARIANT " + line + " " + status);
                accepted.put(hint.header, hint);
            } catch (IllegalArgumentException e) {
                System.out.println("INVARIANT " + line + " UNKNOWN " + e.getMessage());
            }
        }
        return accepted;
    }

    private Var lookup(IR ir, String name) {
        var vars = ir.getVars().stream().filter(v -> v.getName().equals(name)
                && v.getType() instanceof IntType && !v.isConst()).toList();
        if (vars.size() != 1) throw new IllegalArgumentException("ambiguous or missing int " + name);
        Var variable = vars.get(0);
        variables.add(variable);
        return variable;
    }

    private void parse(IR ir, String text) {
        var finite = Pattern.compile("(\\w+)\\s+in\\s*\\{([^}]+)}").matcher(text);
        if (finite.matches()) {
            if (counter != null || !equations.isEmpty()) throw new IllegalArgumentException("mixed domains");
            counter = lookup(ir, finite.group(1));
            candidates.put(counter, text);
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
        // Isolate a unit-coefficient leading variable: a+b == 0 becomes a == 0-b.
        while (left instanceof BinaryExpr b && b.op() != Op.MUL) {
            right = new BinaryExpr(b.op() == Op.ADD ? Op.SUB : Op.ADD, right, b.right());
            left = b.left();
        }
        if (!(left instanceof Variable v) || equations.putIfAbsent(v.var(), right) != null) {
            throw new IllegalArgumentException("use a distinct leading variable per equality");
        }
        candidates.put(v.var(), text);
    }

    // Each free variable gets its own atom. Substitution shares that atom across
    // the equations of this loop only. No equality is asserted between old inputs.
    void bind(IntEGraph graph, Map<Var, Id> terms) {
        var pending = new HashSet<Var>();
        Function<Var, Id> resolve = new Function<>() {
            public Id apply(Var v) {
                if (terms.containsKey(v)) return terms.get(v);
                if (!pending.add(v)) throw new IllegalArgumentException("cyclic definitions");
                Expr e = equations.get(v);
                Id result = e == null ? graph.fresh(v.getName() + "@head") : e.eval(graph, this);
                terms.put(v, result);
                pending.remove(v);
                return result;
            }
        };
        for (Var var : variables) resolve.apply(var);
    }

    Map<Var, Id> exitTerms() {
        return exitTerms;
    }
}
