package pku;

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.type.IntType;
import pku.IntEGraph.Id;

import javax.lang.model.SourceVersion;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import java.util.regex.Pattern;

/** User-declared proof variables scoped to one loop, never added to Tai-e IR. */
final class GhostVariables {
    private static final Pattern DECL = Pattern.compile("ghost\\s+(?:int\\s+)?(\\S+?)\\s*=(?!=)\\s*(.+)");
    private static final Pattern UPDATE = Pattern.compile("update\\s+(\\S+?)\\s*=(?!=)\\s*(.+)");
    private final Map<String, Var> names = new LinkedHashMap<>();
    private final Map<Var, Expr> initial = new LinkedHashMap<>();
    private final Map<Var, Expr> updates = new LinkedHashMap<>();

    boolean isEmpty() {
        return names.isEmpty();
    }

    Var get(String name) {
        return names.get(name);
    }

    // 只从用户给出的注解创建变量。用独立的 Var 作为证明状态的键，
    // 不向方法的变量表写入任何项，也不占用真实局部变量的编号。
    List<String> parse(IR ir, List<String> lines, Function<String, Var> real) {
        List<String> equations = new ArrayList<>();
        Map<String, String> steps = new LinkedHashMap<>();
        for (String line : lines) {
            String text = line.endsWith(";") ? line.substring(0, line.length() - 1).strip() : line;
            if (text.length() > 256) throw new IllegalArgumentException("loop annotation too long");
            var decl = DECL.matcher(text);
            var step = UPDATE.matcher(text);
            if (decl.matches()) {
                String name = decl.group(1);
                if (!SourceVersion.isIdentifier(name) || SourceVersion.isKeyword(name)
                        || names.containsKey(name) || ir.getVars().stream().anyMatch(v -> v.getName().equals(name))) {
                    throw new IllegalArgumentException("invalid or conflicting ghost " + name);
                }
                Var ghost = new Var(ir.getMethod(), name, IntType.INT, -1 - names.size());
                names.put(name, ghost);
                // 初值只允许引用真实变量，因而没有声明顺序依赖或循环初始化。
                initial.put(ghost, new Expr.Parser(real, decl.group(2)).parse());
            } else if (step.matches()) {
                String name = step.group(1);
                if (steps.putIfAbsent(name, step.group(2)) != null) {
                    throw new IllegalArgumentException("duplicate update for " + name);
                }
            } else {
                equations.add(text);
            }
        }
        // 先读完全部声明，再解析更新；一个更新可以读取另一个 ghost 的旧值。
        steps.forEach((name, text) -> {
            Var target = names.get(name);
            if (target == null) throw new IllegalArgumentException("undeclared ghost " + name);
            updates.put(target, new Expr.Parser(
                    token -> names.containsKey(token) ? names.get(token) : real.apply(token), text).parse());
        });
        if (!isEmpty() && equations.isEmpty()) {
            throw new IllegalArgumentException("ghost requires an invariant");
        }
        return equations;
    }

    // 程序第一次到达循环头时计算初值。之后每条回边执行一次并行赋值：
    // 所有右侧都读取本轮结束时的真实变量和上一轮的 ghost，最后统一写回。
    // 未写 update 的 ghost 保留旧值，可以记录进入循环时的快照。
    void atHeader(boolean backedge, IntEGraph graph, Map<Var, Id> state, Function<Var, Id> read) {
        var actions = backedge ? updates : initial;
        if (actions.isEmpty()) return;
        Map<Var, Id> next = new LinkedHashMap<>();
        actions.forEach((ghost, expr) -> next.put(ghost, expr.eval(graph, read)));
        state.putAll(next);
    }

    void hide(Map<Var, Id> terms) {
        // 真实变量仍能共享含同一 ghost 的项，ghost 自身绝不写回主分析。
        for (Var ghost : names.values()) terms.remove(ghost);
    }
}
