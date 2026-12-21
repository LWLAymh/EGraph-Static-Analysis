package pku;

import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.IntType;

import java.util.*;

/** Prove return equalities. Prefer unconditional results over guarded summaries. */
final class ContractInference {
    private static final int MAX_METHODS = 64;
    private static final int MAX_CANDIDATES = 32;
    private final Map<JMethod, FunctionContract> proven;
    private final Set<JMethod> eligible = new LinkedHashSet<>();
    private final Set<JMethod> visited = new HashSet<>();
    private final Set<JMethod> noBase = new HashSet<>();

    ContractInference(Map<JMethod, FunctionContract> proven) {
        this.proven = proven;
    }

    // 有手写声明时由原验证器负责，声明失败也不静默替换。先分析被调用方，
    // 以便在调用方中复用已验证的摘要。visited 只防止重复遍历，不表示已证明。
    void infer(List<JMethod> methods, Set<String> declared) {
        for (var m : methods.stream().sorted(Comparator.comparing(JMethod::getSignature)).toList()) {
            if (m.isStatic() && !m.isNative() && !m.isAbstract() && m.getReturnType() instanceof IntType
                    && m.getParamTypes().stream().allMatch(IntType.class::isInstance)
                    && !declared.contains(m.getName())) {
                eligible.add(m);
                if (eligible.size() == MAX_METHODS) break;
            }
        }
        // 自动推导额外要求存在一条不依赖无穷递归的返回路径。先把应用内
        // 静态函数视为不能返回，找到基例后再开放调用它的路径，直到不动点。
        // 无返回值的中间函数也要检查。未建模的库调用和异常处理仍视为可能返回。
        for (var m : methods) {
            if (m.isStatic() && !m.isNative() && !m.isAbstract()
                    && m.getIR().getExceptionEntries().isEmpty()) {
                noBase.add(m);
            }
        }
        while (noBase.removeIf(this::mayReturn)) {
            // 上一轮找到的返回路径可供仍在集合中的调用方使用。
        }
        for (var m : eligible) visit(m);
    }

    // 这里只检查控制流的必要条件。即使找到路径，候选等式仍须通过逐路径验证。
    private boolean mayReturn(JMethod method) {
        var ir = method.getIR();
        var seen = new BitSet();
        var pending = new ArrayDeque<Integer>();
        pending.add(0);
        while (!pending.isEmpty()) {
            int pc = pending.remove();
            if (pc >= ir.getStmts().size() || seen.get(pc)) continue;
            seen.set(pc);
            var stmt = ir.getStmt(pc);
            if (stmt instanceof Return) return true;
            if (stmt instanceof Invoke call && call.isStatic()
                    && noBase.contains(call.getMethodRef().resolveNullable())) {
                continue;
            }
            if (stmt instanceof SwitchStmt jump) {
                for (var option : jump.getCaseTargets()) pending.add(option.second().getIndex());
                pending.add(jump.getDefaultTarget().getIndex());
            }
            int target = LoopHint.target(stmt);
            if (target >= 0) pending.add(target);
            if (stmt.canFallThrough()) pending.add(pc + 1);
        }
        return false;
    }

    private void visit(JMethod method) {
        if (!visited.add(method)) return;
        for (var stmt : method.getIR()) {
            if (stmt instanceof Invoke call && call.isStatic()) {
                var target = call.getMethodRef().resolveNullable();
                if (eligible.contains(target)) visit(target);
            }
        }
        if (noBase.contains(method)) {
            System.out.println("CONTRACT " + method.getName() + " UNKNOWN no non-recursive return");
            return;
        }
        var options = templates(method);
        if (prove(method, options, null)) return;
        // 只有无条件摘要找不到时，才尝试分支中直接比较过的形参等式。
        // 前提保存在摘要内。每个调用点仍须用实际参数单独证明它。
        Set<String> guards = new LinkedHashSet<>();
        var params = method.getIR().getParams();
        for (var stmt : method.getIR()) {
            if (!(stmt instanceof If branch)) continue;
            var cond = branch.getCondition();
            if (cond.getOperator() != ConditionExp.Op.EQ && cond.getOperator() != ConditionExp.Op.NE) continue;
            Var a = cond.getOperand1(), b = cond.getOperand2();
            if (a != b && params.contains(a) && params.contains(b)) {
                String guard = a.getName() + " == " + b.getName();
                if (guards.add(guard) && prove(method, options, guard)) return;
                if (guards.size() == 2) break;
            }
        }
        int attempts = options.size() * (1 + guards.size());
        System.out.println("CONTRACT " + method.getName() + " UNKNOWN no proof among " + attempts + " candidates");
    }

    private boolean prove(JMethod method, List<String> options, String guard) {
        var known = new HashMap<>(proven);
        for (String expr : options) {
            // 每个候选从空证明图开始。只对更浅的自身递归调用使用该候选，
            // 其他函数必须已有证明，或在当前证明中直接展开它的 IR。
            try {
                String post = "ensures result == " + expr;
                var spec = FunctionContract.parse(method, guard == null
                        ? List.of(post) : List.of("requires " + guard, post));
                known.put(method, spec);
                new ContractVerifier(spec, known).verifyInferred(eligible);
                proven.put(method, spec);
                String prefix = guard == null ? "" : "requires " + guard + " => ";
                System.out.println("CONTRACT " + method.getName() + " INFERRED " + prefix + "result == " + expr);
                return true;
            } catch (IllegalArgumentException unknown) {
                // 当前候选未获证明，下一次验证不会继承其等式。
            }
        }
        return false;
    }

    // 模板限于形参、常量和常见的算术组合。常量也从 IR 中提取，候选数有上限。
    private static List<String> templates(JMethod method) {
        var ir = method.getIR();
        var vars = ir.getParams().stream().limit(4).map(Var::getName).toList();
        Set<Integer> constants = new LinkedHashSet<>(List.of(0, 1, -1, 2));
        for (var stmt : ir) {
            if (stmt instanceof AssignLiteral assign && assign.getRValue() instanceof IntLiteral n) {
                constants.add(n.getValue());
            }
            if (constants.size() >= 10) break;
        }
        Set<String> options = new LinkedHashSet<>(vars);
        for (String x : vars) {
            options.add("-" + x);
            options.add("2 * " + x);
            options.add(x + " + 1");
            options.add(x + " - 1");
            options.add(x + " * " + x);
        }
        // 直线函数还能从返回表达式本身提出较复杂的候选，例如 (x+1)*y。
        // 即使是从 IR 读出的式子，也必须在入口参数快照上单独验证。
        var terms = new CandidateTerms(ir.getParams());
        for (var stmt : ir) {
            if (stmt instanceof Return ret) {
                String actual = terms.expression(ret.getValue());
                if (actual != null) options.add(actual);
                break;
            }
            if (LoopHint.target(stmt) >= 0 || !stmt.canFallThrough()) break;
            terms.transfer(stmt);
        }
        for (int i = 0; i < vars.size(); i++) {
            for (int j = i + 1; j < vars.size(); j++) {
                String x = vars.get(i), y = vars.get(j);
                options.add(x + " + " + y);
                options.add(x + " - " + y);
                options.add(y + " - " + x);
                options.add(x + " * " + y);
            }
        }
        for (int k : constants) options.add(String.valueOf(k));
        for (int k : constants) {
            if (k == 0 || k == 1 || k == -1) continue;
            for (String x : vars) {
                options.add(k + " * " + x);
                options.add(x + " + " + k);
                options.add(x + " - " + k);
            }
        }
        return options.stream().limit(MAX_CANDIDATES).toList();
    }
}
