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
    final Set<JMethod> dependencies = new LinkedHashSet<>();

    // 记录加减常量的逆运算。按具体 ID 索引，未命中的表达式保守处理。
    private record Inverse(Op op, int k) {}
    private final Map<Id, Inverse> inverses = new IdentityHashMap<>();

    ContractVerifier(FunctionContract spec, Map<JMethod, FunctionContract> candidates) {
        this.spec = spec;
        this.candidates = candidates;
    }

    // 推断时可在当前路径中展开一层尚无摘要的辅助函数。保存的调用方局部变量
    // 是只读快照。若辅助函数沿相等边复制图，调用方的句柄也要一起复制。
    private record Caller(JMethod target, int resume, Var result, Map<Var, Id> locals) {
        Caller copy(IntEGraph.Fork fork) {
            Map<Var, Id> snapshot = new HashMap<>();
            locals.forEach((v, id) -> snapshot.put(v, fork.copy(id)));
            return new Caller(target, resume, result, snapshot);
        }
    }

    private record Path(int pc, Map<Var, Id> locals, Map<Var, Id> entry, IntEGraph graph,
                        Caller caller, boolean recursive, Map<Id, String> blockedCalls) {
        Path next(int target) {
            return new Path(target, locals, entry, graph, caller, recursive, blockedCalls);
        }

        Path branch(int target) {
            return new Path(target, new HashMap<>(locals), entry, graph, caller, recursive, blockedCalls);
        }

        Path equalEdge(int target, Id a, Id b, Map<Id, Inverse> inverses) {
            var fork = graph.new Fork();
            Map<Var, Id> values = new HashMap<>(), inputs = new HashMap<>();
            locals.forEach((var, id) -> values.put(var, fork.copy(id)));
            entry.forEach((var, id) -> inputs.put(var, fork.copy(id)));
            // 只在相等分支的副本中创建同余上下文，避免干扰其他路径的饱和。
            // 若 a 是 x-k，先将 (x-k)+k 与 x 合并。令 a == 0 后，rebuild
            // 会把 x 与 0+k 合并，因而能证明 x == k。
            for (Id operand : List.of(a, b)) {
                var inverse = caller == null ? null : inverses.get(operand);
                if (inverse != null) {
                    fork.graph.apply(inverse.op, fork.copy(operand), fork.graph.literal(inverse.k), false);
                }
            }
            // 诊断与具体的未知调用结果绑定。复制图后，旧图的 ID 不能用于查找。
            var blocked = new IdentityHashMap<Id, String>();
            blockedCalls.forEach((id, reason) -> blocked.put(fork.copy(id), reason));
            fork.graph.assumeEqual(fork.copy(a), fork.copy(b));
            return new Path(target, values, inputs, fork.graph,
                    caller == null ? null : caller.copy(fork), recursive, blocked);
        }
    }

    // 只在确定相等或两边都是常量时决定分支。未知的大小关系不产生任何约束。
    private void branch(Path path, If stmt, Deque<Path> pending) {
        var cond = stmt.getCondition();
        int target = forward(stmt), next = path.pc + 1;
        if (cond.getOperand1().getType() instanceof IntType
                && cond.getOperand2().getType() instanceof IntType) {
            Id a = read(path, cond.getOperand1());
            Id b = read(path, cond.getOperand2());
            var op = cond.getOperator();
            if (IntEGraph.same(a, b) || (a.exactConstant() != null && b.exactConstant() != null)) {
                int order = IntEGraph.same(a, b) ? 0 : a.exactConstant().compareTo(b.exactConstant());
                boolean take = switch (op) {
                    case EQ -> order == 0;
                    case NE -> order != 0;
                    case LT -> order < 0;
                    case LE -> order <= 0;
                    case GT -> order > 0;
                    case GE -> order >= 0;
                };
                pending.push(path.next(take ? target : next));
                return;
            }
            if (op == ConditionExp.Op.EQ || op == ConditionExp.Op.NE) {
                boolean equalOnJump = op == ConditionExp.Op.EQ;
                // int 回绕不影响 a == b 当且仅当 a - b == 0。不能根据差值的
                // 正负推断 a < b。只在副本上探测，避免消耗后续证明的饱和预算。
                if (a.exactConstant() == null && b.exactConstant() == null) {
                    var fork = path.graph.new Fork();
                    Id x = fork.copy(a), y = fork.copy(b);
                    Id diff = fork.graph.apply(Op.SUB, x, y, false);
                    // 纯模式的消去规则可能只识别 (x + k) - x。
                    if (diff == null || diff.exactConstant() == null) {
                        diff = fork.graph.apply(Op.SUB, y, x, false);
                    }
                    if (diff != null && diff.exactConstant() != null) {
                        boolean equal = diff.exactConstant().signum() == 0;
                        pending.push(path.next(equal == equalOnJump ? target : next));
                        return;
                    }
                }
                pending.push(path.next(equalOnJump ? next : target));
                pending.push(path.equalEdge(equalOnJump ? target : next, a, b, inverses));
                return;
            }
        }
        pending.push(path.branch(target));
        pending.push(path.next(next));
    }

    void verify() {
        verify(Set.of());
    }

    void verifyInferred(Set<JMethod> eligible) {
        if (!verify(eligible)) throw new IllegalArgumentException("no non-recursive return");
    }

    private boolean verify(Set<JMethod> eligible) {
        var ir = spec.method().getIR();
        if (!ir.getExceptionEntries().isEmpty()) throw new IllegalArgumentException("exception handler");
        // 入口快照不随赋值改变。即使函数体修改形参，ensures 中的 x 仍然指 x@entry。
        var graph = new IntEGraph();
        Map<Var, Id> entry = new HashMap<>();
        for (Var param : ir.getParams()) entry.put(param, graph.fresh(param.getName() + "@entry"));
        for (var r : spec.requires()) r.assume(graph, entry::get);
        var pending = new ArrayDeque<Path>();
        pending.push(new Path(0, new HashMap<>(entry), entry, graph, null, false, new IdentityHashMap<>()));
        boolean hasBase = false;
        int budget = eligible.isEmpty() ? 4096 : 512;
        while (!pending.isEmpty()) {
            if (--budget < 0) throw new IllegalArgumentException("proof budget exceeded");
            Path path = pending.pop();
            int pc = path.pc;
            var caller = path.caller;
            var stmt = (caller == null ? ir : caller.target.getIR()).getStmt(pc);
            if (stmt instanceof Return ret) {
                // 只有实际到达的正常出口有证明义务，任意一个卡住就拒绝整个声明。
                Id actual = read(path, ret.getValue());
                if (caller != null) {
                    // 展开结束。返回值绑定到调用方，继续验证外层函数。
                    var locals = new HashMap<>(caller.locals);
                    locals.put(caller.result, actual);
                    pending.push(new Path(caller.resume, locals, path.entry, path.graph,
                            null, path.recursive, path.blockedCalls));
                    continue;
                }
                hasBase |= !path.recursive;
                Id expected = spec.result().eval(path.graph, path.entry::get);
                if (!IntEGraph.same(actual, expected)) {
                    // 未能直接返回某个调用结果时，保留它未满足的前提及实际返回目标。
                    // 即使同一路径遇到过其他阻塞，也不拿那些调用替代当前的诊断。
                    String blocked = actual.exactConstant() == null ? path.blockedCalls.get(actual) : null;
                    String goal = "return line " + stmt.getLineNumber()
                            + " | goal " + path.graph.explainEquality(actual, expected);
                    throw new IllegalArgumentException(blocked == null ? goal : blocked + " | " + goal);
                }
            } else if (stmt instanceof Throw) {
                continue;
            } else if (stmt instanceof If branch) {
                branch(path, branch, pending);
            } else if (stmt instanceof Goto) {
                pending.push(path.next(forward(stmt)));
            } else {
                if (!stmt.canFallThrough() || stmt instanceof SwitchStmt) {
                    throw new IllegalArgumentException("unsupported jump");
                }
                if (!eligible.isEmpty() && stmt instanceof Invoke call && call.isStatic()) {
                    var target = call.getMethodRef().resolveNullable();
                    if (target == spec.method()) {
                        // 即使调用方丢弃返回值，经过递归调用的路径也不能充当基例。
                        path = new Path(pc, path.locals, path.entry, path.graph, caller, true, path.blockedCalls);
                    } else if (call.getResult() != null && call.getResult().getType() instanceof IntType
                            && caller == null && eligible.contains(target) && !candidates.containsKey(target)
                            && target.getIR().getExceptionEntries().isEmpty()) {
                        // f → g → f 时，验证 f 可以直接执行 g，完全不假设 g 的候选。
                        Map<Var, Id> inputs = new HashMap<>();
                        for (int i = 0; i < target.getParamCount(); i++) {
                            inputs.put(target.getIR().getParam(i), read(path, call.getInvokeExp().getArg(i)));
                        }
                        var saved = new Caller(target, pc + 1, call.getResult(), path.locals);
                        pending.push(new Path(0, inputs, path.entry, path.graph,
                                saved, path.recursive, path.blockedCalls));
                        continue;
                    }
                }
                transfer(path, stmt, !eligible.isEmpty());
                pending.push(path.next(pc + 1));
            }
        }
        return hasBase;
    }

    private int forward(Stmt stmt) {
        int target = LoopHint.target(stmt);
        if (target <= stmt.getIndex()) throw new IllegalArgumentException("loop in contract body");
        return target;
    }

    private Id read(Path path, Var v) {
        if (v.isConst() && v.getConstValue() instanceof IntLiteral n) return path.graph.literal(n.getValue());
        return path.locals.computeIfAbsent(v, k -> path.graph.fresh(k.getName()));
    }

    private void transfer(Path path, Stmt stmt, boolean infer) {
        if (!(stmt.getDef().orElse(null) instanceof Var dest) || !(dest.getType() instanceof IntType)) return;
        var graph = path.graph;
        Id term = null;
        if (stmt instanceof Invoke call && call.isStatic()) {
            var target = call.getMethodRef().resolveNullable();
            var callee = target == null ? null : candidates.get(target);
            if (callee != null) {
                // 包括递归和互递归。代入的是当前实参，不能把当前函数自己的
                // ensures 当作本层 return 已经成立，也不在这里递归展开函数体。
                var params = target.getIR().getParams();
                try {
                    term = callee.instantiate(graph,
                            v -> read(path, call.getInvokeExp().getArg(params.indexOf(v))));
                    dependencies.add(target);
                } catch (FunctionContract.UnprovedRequirement blocked) {
                    // 此处不能使用摘要，但仍可验证调用方。每次调用独立生成未知值，
                    // 同一个结果的两次读取仍相等，因此 z-z 可证为零。未用摘要不记依赖。
                    term = graph.fresh(target.getName() + "@IR" + stmt.getIndex());
                    path.blockedCalls.put(term, blocked.getMessage());
                }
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
                if (infer && term != null && b.constant() != null && (op == Op.SUB || op == Op.ADD)) {
                    inverses.put(term, new Inverse(op == Op.SUB ? Op.ADD : Op.SUB, b.constant()));
                }
            }
        } else if (stmt instanceof Unary unary && unary.getRValue() instanceof NegExp neg) {
            term = graph.apply(Op.SUB, graph.literal(0), read(path, neg.getOperand()), false);
        }
        // 未建模的 int 结果（含无契约调用、读堆）每次取独立的新符号。
        path.locals.put(dest, term != null ? term : graph.fresh(dest.getName() + "@IR" + stmt.getIndex()));
    }
}
