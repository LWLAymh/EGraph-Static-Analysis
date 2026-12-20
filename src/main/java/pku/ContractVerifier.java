package pku;

import pascal.taie.ir.exp.*;
import pascal.taie.ir.stmt.*;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.IntType;
import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

import java.util.*;

/** Check partial correctness over Tai-e IR. No recursive Java calls or input enumeration. */
final class ContractVerifier {
    private final FunctionContract spec;
    private final Map<JMethod, FunctionContract> candidates;
    private final IntEGraph graph = new IntEGraph();
    private final Map<Var, Id> entry = new HashMap<>();
    final Set<JMethod> dependencies = new LinkedHashSet<>();

    ContractVerifier(FunctionContract spec, Map<JMethod, FunctionContract> candidates) {
        this.spec = spec;
        this.candidates = candidates;
    }

    private record Path(int pc, Map<Var, Id> locals, EGraphGuards facts) {}

    void verify() {
        var ir = spec.method().getIR();
        if (!ir.getExceptionEntries().isEmpty()) throw new IllegalArgumentException("exception handler");
        // 入口快照不随赋值改变。即使函数体修改形参，ensures 中的 x 仍然指 x@entry。
        var facts = new EGraphGuards(graph);
        for (Var param : ir.getParams()) entry.put(param, graph.fresh(param.getName() + "@entry"));
        for (var r : spec.requires()) {
            if (!facts.restrict(entry.get(r.parameter()), r.op(), r.constant())) {
                throw new IllegalArgumentException("inconsistent " + r.text());
            }
        }
        var pending = new ArrayDeque<Path>();
        pending.push(new Path(0, new HashMap<>(entry), facts));
        int budget = 4096;
        while (!pending.isEmpty()) {
            if (--budget < 0) throw new IllegalArgumentException("proof budget exceeded");
            Path path = pending.pop();
            int pc = path.pc;
            var stmt = ir.getStmt(pc);
            if (stmt instanceof Return ret) {
                // 只有实际到达的正常出口有证明义务，任意一个卡住就拒绝整个声明。
                Id actual = read(path, ret.getValue());
                Id expected = spec.result().eval(graph, v -> path.facts.simplify(entry.get(v)));
                expected = path.facts.simplify(expected);
                if (!IntEGraph.same(actual, expected)) {
                    throw new IllegalArgumentException("return line " + stmt.getLineNumber()
                            + " | goal " + graph.explainEquality(actual, expected));
                }
            } else if (stmt instanceof Throw) {
                continue;
            } else if (stmt instanceof If branch) {
                var cond = branch.getCondition();
                // 非 int 的定义没有对应的整数项，不能拿旧的局部绑定排除分支。
                if (!(cond.getOperand1().getType() instanceof IntType)
                        || !(cond.getOperand2().getType() instanceof IntType)) {
                    pending.push(new Path(forward(stmt), new HashMap<>(path.locals), path.facts.copy()));
                    pending.push(new Path(pc + 1, path.locals, path.facts));
                    continue;
                }
                Id a = read(path, cond.getOperand1());
                Id b = read(path, cond.getOperand2());
                var taken = path.facts.copy();
                if (taken.assume(a, cond.getOperator(), b)) {
                    pending.push(new Path(forward(stmt), new HashMap<>(path.locals), taken));
                }
                if (path.facts.assume(a, EGraphGuards.negate(cond.getOperator()), b)) {
                    pending.push(new Path(pc + 1, path.locals, path.facts));
                }
            } else if (stmt instanceof Goto) {
                pending.push(new Path(forward(stmt), path.locals, path.facts));
            } else {
                if (!stmt.canFallThrough() || stmt instanceof SwitchStmt) {
                    throw new IllegalArgumentException("unsupported jump");
                }
                transfer(path, stmt);
                pending.push(new Path(pc + 1, path.locals, path.facts));
            }
        }
    }

    private int forward(Stmt stmt) {
        int target = LoopHint.target(stmt);
        if (target <= stmt.getIndex()) throw new IllegalArgumentException("loop in contract body");
        return target;
    }

    private Id read(Path path, Var v) {
        if (v.isConst() && v.getConstValue() instanceof IntLiteral n) return graph.literal(n.getValue());
        return path.facts.simplify(path.locals.computeIfAbsent(v, k -> graph.fresh(k.getName())));
    }

    private void transfer(Path path, Stmt stmt) {
        if (!(stmt.getDef().orElse(null) instanceof Var dest) || !(dest.getType() instanceof IntType)) return;
        Id term = null;
        if (stmt instanceof Invoke call && call.isStatic()) {
            var target = call.getMethodRef().resolve();
            var callee = candidates.get(target);
            if (callee != null) {
                // 包括递归和互递归。代入的是当前实参，不能把当前函数自己的
                // ensures 当作本层 return 已经成立，也不在这里递归展开函数体。
                var params = target.getIR().getParams();
                term = callee.instantiate(graph, path.facts,
                        v -> read(path, call.getInvokeExp().getArg(params.indexOf(v))));
                dependencies.add(target);
            }
        } else if (stmt instanceof AssignLiteral assign && assign.getRValue() instanceof IntLiteral n) {
            term = graph.literal(n.getValue());
        } else if (stmt instanceof Copy copy) {
            term = read(path, copy.getRValue());
        } else if (stmt instanceof Binary binary && binary.getRValue() instanceof ArithmeticExp exp) {
            Id a = read(path, exp.getOperand1());
            Id b = read(path, exp.getOperand2());
            Op op = Op.valueOf(exp.getOperator().name());
            if (op != Op.DIV && op != Op.REM) {
                term = graph.apply(op, a, b, false);
                if (term != null) path.facts.arithmetic(term, op, a, b);
            }
        } else if (stmt instanceof Unary unary && unary.getRValue() instanceof NegExp neg) {
            term = graph.apply(Op.SUB, graph.literal(0), read(path, neg.getOperand()), false);
        }
        // 未建模的 int 结果（含无契约调用、读堆）每次取独立的新符号。
        path.locals.put(dest, term != null ? term : graph.fresh(dest.getName() + "@IR" + stmt.getIndex()));
    }
}
