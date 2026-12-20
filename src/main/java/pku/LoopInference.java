package pku;

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Binary;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.type.IntType;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.StringJoiner;

/** Guess equations from IR. Only an independent induction proof can turn a guess into a fact. */
final class LoopInference {
    private static final int MAX_VARS = 8;
    private static final int MAX_CANDIDATES = 64;
    private static final int MAX_EQUATIONS = 6;
    private final IR ir;
    private final If guard;
    private final LoopHint loop;
    private final Map<Var, Integer> initial = new LinkedHashMap<>();
    private final Set<Var> changed = new LinkedHashSet<>();
    private final Set<String> candidates = new LinkedHashSet<>();
    private final Set<Integer> scales = new LinkedHashSet<>(List.of(2));

    private LoopInference(IR ir, LoopHint loop) {
        this.ir = ir;
        this.loop = loop;
        guard = (If) ir.getStmt(loop.header);
    }

    static Map<Integer, LoopHint> infer(IR ir, IntEGraph graph) {
        Map<Integer, LoopHint> accepted = new LinkedHashMap<>();
        Set<Integer> lines = new LinkedHashSet<>();
        for (Stmt stmt : ir) {
            int target = LoopHint.target(stmt);
            if (target >= 0 && target < stmt.getIndex() && ir.getStmt(target) instanceof If head
                    && LoopHint.target(head) > stmt.getIndex()) {
                lines.add(head.getLineNumber());
            }
        }
        for (int line : lines) {
            try {
                var loop = LoopHint.locate(ir, line);
                var inference = new LoopInference(ir, loop);
                inference.discover();
                if (loop.equations.isEmpty() && loop.counter == null) {
                    System.out.println("INVARIANT " + line + " UNKNOWN no independent proof");
                    continue;
                }
                loop.prepareExit(graph);
                accepted.put(loop.header, loop);
                for (var eq : loop.equations) report(line, eq.text());
                if (loop.counter != null) report(line, loop.counterText);
            } catch (IllegalArgumentException e) {
                System.out.println("INVARIANT " + line + " UNKNOWN " + e.getMessage());
            }
        }
        return accepted;
    }

    private static void report(int line, String text) {
        System.out.println("INVARIANT " + line + " INFERRED " + text);
    }

    // 入口扫描只提供候选常数，不做控制流合并。即使猜错，也要从 main
    // 入口沿所有可能的路径重新证明，不能将猜测作为证明的前提。
    private void discover() {
        for (Stmt stmt : ir.getStmts().subList(0, loop.exit)) {
            if (stmt.getIndex() > loop.header && stmt instanceof Binary bin
                    && bin.getRValue() instanceof ArithmeticExp exp && scales.size() < 4) {
                for (Var operand : List.of(exp.getOperand1(), exp.getOperand2())) {
                    if (operand.isConst() && operand.getConstValue() instanceof IntLiteral n
                            && n.getValue() > 1) scales.add(n.getValue());
                }
            }
            if (!(stmt.getDef().orElse(null) instanceof Var v) || v.isConst()
                    || !(v.getType() instanceof IntType) || !v.getName().matches("[\\p{L}_][\\p{L}\\p{N}_]*")) continue;
            if (stmt.getIndex() < loop.header) {
                Integer value = null;
                if (stmt instanceof AssignLiteral assign && assign.getRValue() instanceof IntLiteral n) {
                    value = n.getValue();
                } else if (stmt instanceof Copy copy) {
                    value = literal(copy.getRValue());
                }
                initial.put(v, value);
            } else if (initial.containsKey(v)) {
                changed.add(v);
            }
        }
        if (changed.isEmpty()) return;
        // 先尝试出口真正用到的关系，再补充与查询无关的通用模板。
        exitCandidates();
        templates();

        for (String text : candidates) {
            if (loop.equations.size() >= MAX_EQUATIONS) break;
            var single = prove(text);
            if (single == null) continue;
            // 这里收集的都已单独证毕。下一次 prove 不会读取 loop 中的任何等式。
            loop.parse(ir, text);
        }
        inferCounter();
    }

    private LoopHint prove(String text) {
        var single = new LoopHint(guard);
        try {
            single.parse(ir, text);
            if (single.variables.stream().noneMatch(changed::contains)) return null;
            var verifier = new InvariantVerifier(ir, single);
            return verifier.verify().equals("VERIFIED") ? single : null;
        } catch (IllegalArgumentException unsupported) {
            return null;
        }
    }

    private Integer literal(Var v) {
        if (v.isConst() && v.getConstValue() instanceof IntLiteral n) return n.getValue();
        return initial.get(v);
    }

    private void add(String left, String right) {
        if (candidates.size() >= MAX_CANDIDATES || left.equals(right)) return;
        if (!candidates.contains(right + " == " + left)) candidates.add(left + " == " + right);
    }

    // 从出口处的直线代码还原表达式。例如 t1=x*x, t2=4*y, t3=t1-t2
    // 会提出 x*x == 4*y。这里只生成猜测，并不使用 .out 或源码注解。
    private void exitCandidates() {
        var terms = new CandidateTerms(initial.keySet());
        for (int i = loop.exit; i < Math.min(ir.getStmts().size(), loop.exit + 48); i++) {
            Stmt stmt = ir.getStmt(i);
            if (LoopHint.target(stmt) >= 0 || !stmt.canFallThrough()) break;
            // 先读右侧再更新目标，防止 x = x - y 覆盖旧的 x。
            if (stmt instanceof Binary bin && bin.getRValue() instanceof ArithmeticExp exp
                    && exp.getOperator() == ArithmeticExp.Op.SUB) {
                String a = terms.expression(exp.getOperand1()), b = terms.expression(exp.getOperand2());
                if (a != null && b != null) add(a, b);
            }
            terms.transfer(stmt);
            if (stmt instanceof Binary bin && bin.getRValue() instanceof ArithmeticExp exp
                    && exp.getOperator() == ArithmeticExp.Op.ADD) {
                String sum = terms.expression(bin.getLValue());
                if (sum != null) add(sum, "0");
            }
        }
    }

    private void templates() {
        var vars = new ArrayList<>(changed.stream().limit(MAX_VARS).toList());
        for (Var v : initial.keySet()) {
            if (vars.size() == MAX_VARS) break;
            if (!changed.contains(v)) vars.add(v);
        }
        for (int i = 0; i < vars.size() && changed.contains(vars.get(i)); i++) {
            Var x = vars.get(i);
            Integer a = initial.get(x);
            if (a != null) add(x.getName(), a.toString());
            for (int j = i + 1; j < vars.size(); j++) {
                Var y = vars.get(j);
                Integer b = initial.get(y);
                String u = x.getName(), v = y.getName();
                int sum = a != null && b != null ? a + b : 0;
                int diff = a != null && b != null ? a - b : 0;
                add(u + " + " + v, Integer.toString(sum));
                if (diff == 0) add(u, v);
                else add(u + " - " + v, Integer.toString(diff));
            }
        }
        for (Var x : vars) {
            if (!changed.contains(x)) continue;
            for (Var y : vars) {
                if (x == y) continue;
                String u = x.getName(), v = y.getName();
                add(u, v + " * " + v);
                for (int k : scales) add(u, k + " * " + v);
                for (Var z : vars) {
                    if (x != z && y.getIndex() < z.getIndex()) add(u, v + " * " + z.getName());
                }
            }
        }
    }

    // 小常数边界给出一个有限值集合的猜测。对每个可能的计数器值独立
    // 检查所有回边，验证成功后才允许主分析按值区分上下文。
    private void inferCounter() {
        var cond = guard.getCondition();
        Var counter = cond.getOperand1();
        Integer start = initial.get(counter);
        Integer bound = literal(cond.getOperand2());
        if (start == null || bound == null || !changed.contains(counter)) return;
        long span = Math.abs((long) bound - start);
        if (span < 1 || span > 15) return;
        var values = new StringJoiner(",", counter.getName() + " in {", "}");
        for (int i = 0; i <= span; i++) {
            values.add(Integer.toString(start + i * Integer.compare(bound, start)));
        }
        var single = prove(values.toString());
        if (single != null) {
            loop.counter = single.counter;
            loop.values.addAll(single.values);
            loop.counterText = single.counterText;
        }
    }
}
