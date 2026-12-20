package pku;

import pascal.taie.World;
import pascal.taie.ir.exp.ConditionExp.Op;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.IntType;
import pku.IntEGraph.Id;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import java.util.function.Function;
import java.util.regex.Pattern;

/** Only an equality about a normal return, never a replacement for the callee's effects. */
record FunctionContract(JMethod method, List<Requirement> requires, Expr result) {
    record Requirement(Var parameter, Op op, int constant, String text) {}
    private static final Pattern PRE = Pattern.compile(
            "requires?\\s+([\\w$]+)\\s*(==|!=|<=|>=|<|>)\\s*(-?\\d+)");
    private static final Pattern POST = Pattern.compile("ensures?\\s+result\\s*==\\s*(.+)");

    private static FunctionContract parse(JMethod method, List<String> lines) {
        if (!method.isStatic() || method.isAbstract() || method.isNative()
                || !(method.getReturnType() instanceof IntType)) {
            throw new IllegalArgumentException("expected static int method");
        }
        Map<String, Var> params = new HashMap<>();
        for (Var v : method.getIR().getParams()) {
            if (!(v.getType() instanceof IntType) || params.put(v.getName(), v) != null) {
                throw new IllegalArgumentException("expected distinct int parameters");
            }
        }
        Function<String, Var> lookup = name -> {
            Var param = params.get(name);
            if (param == null) throw new IllegalArgumentException("unknown parameter " + name);
            return param;
        };
        List<Requirement> requires = new ArrayList<>();
        Expr result = null;
        for (String line : lines) {
            var pre = PRE.matcher(line);
            var post = POST.matcher(line);
            if (line.length() > 256) throw new IllegalArgumentException("annotation too long");
            if (pre.matches()) {
                Op op = switch (pre.group(2)) {
                    case "==" -> Op.EQ;
                    case "!=" -> Op.NE;
                    case "<=" -> Op.LE;
                    case ">=" -> Op.GE;
                    case "<" -> Op.LT;
                    case ">" -> Op.GT;
                    default -> throw new IllegalArgumentException(line);
                };
                requires.add(new Requirement(lookup.apply(pre.group(1)), op,
                        Integer.parseInt(pre.group(3)), line));
            } else if (post.matches() && result == null) {
                result = new Expr.Parser(lookup, post.group(1)).parse();
            } else {
                throw new IllegalArgumentException("unsupported or duplicate clause " + line);
            }
        }
        if (result == null) throw new IllegalArgumentException("missing ensures");
        return new FunctionContract(method, List.copyOf(requires), result);
    }

    // 同一份声明既可用于证明函数体里的调用，也可在主分析中实例化。
    // 每次先检查所有前置条件。没有证明的前置条件绝不能拿来缩小实参。
    Id instantiate(IntEGraph graph, EGraphGuards facts, Function<Var, Id> actual) {
        for (Requirement r : requires) {
            Id arg = actual.apply(r.parameter);
            if (!facts.proves(arg, r.op, r.constant)) {
                throw new IllegalArgumentException("call " + method.getName() + " | " + r.text
                        + " | actual " + graph.describe(arg));
            }
        }
        return result.eval(graph, actual);
    }

    static Map<JMethod, FunctionContract> load() {
        String path = System.getProperty("pku.contracts");
        if (path == null) return Map.of();
        Map<String, List<String>> lines = new LinkedHashMap<>();
        try {
            for (String row : Files.readAllLines(Path.of(path))) {
                if (row.isBlank() || row.strip().startsWith("#")) continue;
                String[] pair = row.split(":", 2);
                if (pair.length != 2) throw new IllegalArgumentException("expected method: clause");
                lines.computeIfAbsent(pair[0].strip(), k -> new ArrayList<>()).add(pair[1].strip());
            }
        } catch (IOException | IllegalArgumentException e) {
            System.out.println("CONTRACT file UNKNOWN " + e.getMessage());
            return Map.of();
        }
        if (lines.isEmpty()) return Map.of();
        var methods = World.get().getClassHierarchy().applicationClasses()
                .flatMap(c -> c.getDeclaredMethods().stream()).toList();
        Map<JMethod, FunctionContract> candidates = new LinkedHashMap<>();
        for (var group : lines.entrySet()) {
            String name = group.getKey();
            try {
                var matches = methods.stream().filter(m -> m.getName().equals(name)).toList();
                if (matches.size() != 1) throw new IllegalArgumentException("missing or ambiguous method");
                JMethod target = matches.get(0);
                candidates.put(target, parse(target, group.getValue()));
            } catch (IllegalArgumentException e) {
                System.out.println("CONTRACT " + name + " UNKNOWN " + e.getMessage());
            }
        }

        // 同时归纳：先把各声明当作更浅一层调用的归纳假设，各函数体只检查一次。
        // 记录证明实际依赖的声明，随后反向传播失败，直到剩下的集合对依赖封闭。
        Map<JMethod, Set<JMethod>> callers = new HashMap<>();
        Map<JMethod, String> blocked = new LinkedHashMap<>();
        for (var spec : candidates.values()) {
            var verifier = new ContractVerifier(spec, candidates);
            try {
                verifier.verify();
                for (var dep : verifier.dependencies) {
                    callers.computeIfAbsent(dep, k -> new LinkedHashSet<>()).add(spec.method);
                }
            } catch (IllegalArgumentException e) {
                blocked.put(spec.method, e.getMessage());
            }
        }
        Queue<JMethod> pending = new ArrayDeque<>(blocked.keySet());
        while (!pending.isEmpty()) {
            var failed = pending.remove();
            for (var caller : callers.getOrDefault(failed, Set.of())) {
                if (blocked.putIfAbsent(caller, "dependency " + failed.getName()) == null) {
                    pending.add(caller);
                }
            }
        }
        for (var m : candidates.keySet()) {
            System.out.println("CONTRACT " + m.getName() + (blocked.containsKey(m)
                    ? " UNKNOWN " + blocked.get(m) : " VERIFIED"));
        }
        candidates.keySet().removeAll(blocked.keySet());
        return candidates;
    }
}
