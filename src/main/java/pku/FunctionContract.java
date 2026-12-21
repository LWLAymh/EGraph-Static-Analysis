package pku;

import pascal.taie.World;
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
    record Requirement(Expr left, Expr right, String text) {
        // 验证函数体时才允许假设前置等式。只对加减做可逆移项，
        // 例如 a + 2 == 0 同时给出 a == -2。不能随意约去乘法因子。
        void assume(IntEGraph graph, Function<Var, Id> read) {
            Id a = left.eval(graph, read);
            Id b = right.eval(graph, read);
            graph.assumeEqual(a, b);
            isolate(graph, left, b, read);
            isolate(graph, right, a, read);
        }

        private static void isolate(IntEGraph graph, Expr expr, Id other, Function<Var, Id> read) {
            while (expr instanceof Expr.BinaryExpr b && b.op() != IntEGraph.Op.MUL) {
                var inverse = b.op() == IntEGraph.Op.ADD ? IntEGraph.Op.SUB : IntEGraph.Op.ADD;
                other = graph.apply(inverse, other, b.right().eval(graph, read), false);
                if (other == null) throw new IllegalArgumentException("expression budget exceeded");
                expr = b.left();
                graph.assumeEqual(expr.eval(graph, read), other);
            }
        }
    }

    private static final Pattern PRE = Pattern.compile("requires?\\s+(.+)");
    private static final Pattern POST = Pattern.compile("ensures?\\s+result\\s*==\\s*(.+)");

    static FunctionContract parse(JMethod method, List<String> lines) {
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
                String[] sides = pre.group(1).split("==", -1);
                if (sides.length != 2) {
                    throw new IllegalArgumentException("requires expects an equality | " + line);
                }
                requires.add(new Requirement(new Expr.Parser(lookup, sides[0]).parse(),
                        new Expr.Parser(lookup, sides[1]).parse(), line));
            } else if (post.matches() && result == null) {
                result = new Expr.Parser(lookup, post.group(1)).parse();
            } else {
                throw new IllegalArgumentException("unsupported or duplicate clause " + line);
            }
        }
        if (result == null) throw new IllegalArgumentException("missing ensures");
        return new FunctionContract(method, List.copyOf(requires), result);
    }

    // 调用方可以对未证出的前提保守降级。解析错误、预算耗尽等其他失败仍交给验证器处理。
    static final class UnprovedRequirement extends IllegalArgumentException {
        UnprovedRequirement(String message) {
            super(message);
        }
    }

    // 同一份声明既可用于证明函数体里的调用，也可在主分析中实例化。
    // 每次先检查所有前置条件。没有证明的前置条件绝不能拿来缩小实参。
    Id instantiate(IntEGraph graph, Function<Var, Id> actual) {
        for (Requirement r : requires) {
            Id left = r.left.eval(graph, actual);
            Id right = r.right.eval(graph, actual);
            if (!IntEGraph.same(left, right)) {
                throw new UnprovedRequirement("call " + method.getName() + " | " + r.text
                        + " | goal " + graph.explainEquality(left, right));
            }
        }
        return result.eval(graph, actual);
    }

    static Map<JMethod, FunctionContract> load() {
        String path = System.getProperty("pku.contracts");
        boolean infer = Boolean.getBoolean("pku.inferContracts");
        if (path == null && !infer) return Map.of();
        Map<String, List<String>> lines = new LinkedHashMap<>();
        try {
            for (String row : path == null ? List.<String>of() : Files.readAllLines(Path.of(path))) {
                if (row.isBlank() || row.strip().startsWith("#")) continue;
                String[] pair = row.split(":", 2);
                if (pair.length != 2) throw new IllegalArgumentException("expected method: clause");
                lines.computeIfAbsent(pair[0].strip(), k -> new ArrayList<>()).add(pair[1].strip());
            }
        } catch (IOException | IllegalArgumentException e) {
            System.out.println("CONTRACT file UNKNOWN " + e.getMessage());
            return Map.of();
        }
        if (lines.isEmpty() && !infer) return Map.of();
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
        if (infer) new ContractInference(candidates).infer(methods, lines.keySet());
        return candidates;
    }
}
