package pku;

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.*;
import pascal.taie.ir.stmt.*;
import pascal.taie.language.type.IntType;
import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.Map;

/**
 * Prove an inductive invariant on the IR, independently of the worklist result.
 * Both successors of an unknown branch must pass. An unproved candidate
 * yields UNKNOWN without searching for program inputs.
 */
final class InvariantVerifier {
    private final IR ir;
    private final LoopHint hint;
    private final IntEGraph graph = new IntEGraph();
    private int budget = 4096;

    InvariantVerifier(IR ir, LoopHint hint) {
        this.ir = ir;
        this.hint = hint;
    }

    String verify() {
        try {
            // Initiation: start at program entry without assuming the candidate.
            String blocked = checkPaths(0, new HashMap<>(), false);
            if (blocked != null) return "UNKNOWN initiation | " + blocked;

            // Preservation: start with arbitrary fresh locals satisfying the
            // whole conjunction. Each finite value is checked independently.
            if (hint.counter == null) {
                Map<Var, Id> seed = new HashMap<>();
                hint.bind(graph, seed);
                blocked = checkPaths(hint.header, seed, true);
                if (blocked != null) return "UNKNOWN preservation | " + blocked;
            } else {
                for (int n : hint.values) {
                    Map<Var, Id> seed = new HashMap<>();
                    seed.put(hint.counter, graph.literal(n));
                    blocked = checkPaths(hint.header, seed, true);
                    if (blocked != null) return "UNKNOWN preservation | " + blocked;
                }
            }
            return "VERIFIED";
        } catch (IllegalArgumentException e) {
            return "UNKNOWN " + e.getMessage();
        }
    }

    private record Path(int pc, Map<Var, Id> locals) {}

    // Enumerate forward paths to the first header (or the next visit on a step).
    // For a break or a normal exit there is no obligation to re-establish the fact.
    // Return the first unresolved obligation, or null if all paths pass.
    private String checkPaths(int start, Map<Var, Id> seed, boolean step) {
        var pending = new ArrayDeque<Path>();
        if (step) {
            If guard = (If) ir.getStmt(hint.header);
            if (Boolean.TRUE.equals(decide(guard.getCondition(), seed))) return null;
            // Only the fall-through edge enters the body. All later visits are backedges.
            start++;
        }
        pending.push(new Path(start, seed));
        while (!pending.isEmpty()) {
            Path path = pending.pop();
            int pc = path.pc();
            var state = path.locals();
            if (--budget < 0) throw new IllegalArgumentException("proof budget exceeded");
            if (pc == hint.header) {
                // 第一次到达时初始化，回边（含 continue）才执行更新。
                // 归纳步从任意满足不变量的循环头状态出发，不能重新使用初值。
                hint.ghosts.atHeader(step, graph, state, v -> read(state, v));
                String blocked = obstruction(state);
                if (blocked != null) return blocked;
                continue;
            }
            if (pc >= hint.exit) continue;
            Stmt stmt = ir.getStmt(pc);
            if (stmt instanceof Return || stmt instanceof Throw) continue;
            if (stmt instanceof If branch) {
                Boolean take = decide(branch.getCondition(), state);
                if (!Boolean.FALSE.equals(take)) {
                    pending.push(new Path(LoopHint.target(stmt), new HashMap<>(state)));
                }
                if (!Boolean.TRUE.equals(take)) pending.push(new Path(pc + 1, state));
            } else if (stmt instanceof Goto) {
                pending.push(new Path(LoopHint.target(stmt), new HashMap<>(state)));
            } else {
                if (!stmt.canFallThrough()) throw new IllegalArgumentException("unsupported jump");
                transfer(stmt, state);
                pending.push(new Path(pc + 1, state));
            }
        }
        return null;
    }

    private String obstruction(Map<Var, Id> state) {
        if (hint.counter != null) {
            Id id = read(state, hint.counter);
            if (id.constant() != null && hint.values.contains(id.constant())) return null;
            return "candidate [" + hint.counterText + "] | goal "
                    + graph.describe(id) + " in " + hint.values;
        }
        // 同时检查每一条等式，后继状态中的待证目标不能作为新的假设。
        for (var eq : hint.equations) {
            Id left = eq.left().eval(graph, v -> read(state, v));
            Id right = eq.right().eval(graph, v -> read(state, v));
            if (!IntEGraph.same(left, right)) {
                return "candidate [" + eq.text() + "] | goal "
                        + graph.explainEquality(left, right);
            }
        }
        return null;
    }

    private Id read(Map<Var, Id> state, Var v) {
        if (v.isConst() && v.getConstValue() instanceof IntLiteral n) return graph.literal(n.getValue());
        return state.computeIfAbsent(v, ignored -> graph.fresh(v.getName() + "@head"));
    }

    private Boolean decide(ConditionExp exp, Map<Var, Id> state) {
        if (!(exp.getOperand1().getType() instanceof IntType)) return null;
        Id a = read(state, exp.getOperand1());
        Id b = read(state, exp.getOperand2());
        int order;
        if (IntEGraph.same(a, b)) order = 0;
        else if (a.exactConstant() != null && b.exactConstant() != null) {
            order = a.exactConstant().compareTo(b.exactConstant());
        } else return null;
        return switch (exp.getOperator()) {
            case EQ -> order == 0;
            case NE -> order != 0;
            case LT -> order < 0;
            case LE -> order <= 0;
            case GT -> order > 0;
            case GE -> order >= 0;
        };
    }

    // All unmodelled int definitions get independent unknowns. In particular,
    // a call may return anything but cannot reassign the caller's int locals.
    private void transfer(Stmt stmt, Map<Var, Id> state) {
        if (!(stmt.getDef().orElse(null) instanceof Var dest)
                || !(dest.getType() instanceof IntType)) {
            return;
        }
        Id result = null;
        if (stmt instanceof AssignLiteral assign && assign.getRValue() instanceof IntLiteral n) {
            result = graph.literal(n.getValue());
        } else if (stmt instanceof Copy copy) {
            result = read(state, copy.getRValue());
        } else if (stmt instanceof Binary binary && binary.getRValue() instanceof ArithmeticExp exp) {
            Op op = Op.valueOf(exp.getOperator().name());
            if (op != Op.DIV && op != Op.REM) {
                result = graph.apply(op, read(state, exp.getOperand1()), read(state, exp.getOperand2()), false);
            }
        } else if (stmt instanceof Unary unary && unary.getRValue() instanceof NegExp neg) {
            result = graph.apply(Op.SUB, graph.literal(0), read(state, neg.getOperand()), false);
        }
        state.put(dest, result != null ? result
                : graph.fresh(dest.getName() + "@IR" + stmt.getIndex()));
    }
}
