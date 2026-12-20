package pku;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.StringJoiner;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * Lab A 的整数等式图。每次 solve 建一张图，图中只合并普遍成立的等式。
 * 分支里临时成立的等式由 MySolver 的局部绑定表示，不能在这里 union。
 * 参考 egg 第 3、4 节。小图直接扫描全部父节点重建，不需要维护反向索引。
 */
final class IntEGraph {

    // Keep the algebra independent of the IR frontend. MySolver maps Tai-e operators by name.
    enum Op { ADD, SUB, MUL, DIV, REM }

    // 达到预算时仍可复用已有项，新表达式退回原来的符号域。
    private static final int MAX_NODES = 1024;

    /** 稳定句柄。合并只改变代表元，旧状态仍可用原句柄查询。 */
    static final class Id {
        private final int serial;
        private Id parent = this;
        private Polynomial form;
        private final Integer literal;
        private final List<Node> members = new ArrayList<>();

        private Id(int serial, Integer literal) {
            this.serial = serial;
            this.literal = literal;
        }

        Id root() {
            Id x = this;
            while (x.parent != x) {
                x.parent = x.parent.parent;
                x = x.parent;
            }
            return x;
        }

        Integer constant() {
            return root().literal;
        }
    }

    /**
     * 用稀疏多项式做等价类的额外索引。例：2*a*b + 3 对应 {[a,b]:2, []:3}。
     * 键中是按编号排序的原子，重复出现的因子保留，所以 a*a 与 a 不会混淆。
     * 系数运算直接用 int，溢出与 Java 一样按模 2^32 回绕。
     */
    private record Polynomial(Map<List<Integer>, Integer> terms) {
        private static final int MAX_TERMS = 32;
        private static final int MAX_DEGREE = 12;

        Polynomial {
            terms = Map.copyOf(terms);
        }

        static Polynomial constant(int n) {
            return new Polynomial(n == 0 ? Map.of() : Map.of(List.of(), n));
        }

        static Polynomial atom(int serial) {
            return new Polynomial(Map.of(List.of(serial), 1));
        }

        // 合并同类项：a+a 与 2*a 得到同一个键值对。零系数必须移除。
        private static void collect(Map<List<Integer>, Integer> out,
                List<Integer> factors, int coefficient) {
            int value = out.getOrDefault(factors, 0) + coefficient;
            if (value == 0) out.remove(factors);
            else out.put(factors, value);
        }

        Polynomial add(Polynomial other, boolean subtract) {
            // 加法结合律由展平实现，减法等价于把右侧每个系数取负再相加。
            var out = new HashMap<>(terms);
            other.terms.forEach((key, value) ->
                    collect(out, key, subtract ? -value : value));
            return out.size() <= MAX_TERMS ? new Polynomial(out) : null;
        }

        Polynomial multiply(Polynomial other) {
            var out = new HashMap<List<Integer>, Integer>();
            for (var a : terms.entrySet()) {
                for (var b : other.terms.entrySet()) {
                    // 分配律：左右侧每一对单项式各乘一次。先检查预算，再分配列表。
                    if (a.getKey().size() + b.getKey().size() > MAX_DEGREE) return null;
                    var factors = new ArrayList<>(a.getKey());
                    factors.addAll(b.getKey());
                    factors.sort(Integer::compare);
                    collect(out, List.copyOf(factors), a.getValue() * b.getValue());
                    if (out.size() > MAX_TERMS) return null;
                }
            }
            return new Polynomial(out);
        }
    }

    // 子节点指向等价类。交换律通过固定操作数顺序实现，减法、除法不能交换。
    private record Node(Op op, Id left, Id right) {
        Node canonical() {
            Id a = left.root();
            Id b = right.root();
            if ((op == Op.ADD || op == Op.MUL) && a.serial > b.serial) {
                return new Node(op, b, a);
            }
            return new Node(op, a, b);
        }
    }

    private record Entry(Node node, Id owner) {}

    private int nextId;
    private final Map<Integer, Id> literals = new HashMap<>();
    private final Map<Node, Id> memo = new HashMap<>();
    private final List<Entry> entries = new ArrayList<>();
    // Lab A 唯一的外部整数输入。不同方法里的 Var 编号不能用作全局符号。
    final Id inputLength = new Id(nextId++, null);
    private final Id placeholder = new Id(nextId++, null);

    // A fresh, unconstrained value, distinct from every other proof or loop.
    Id fresh() {
        return new Id(nextId++, null);
    }

    private final Map<Integer, String> symbolNames = new HashMap<>();

    Id fresh(String name) {
        Id id = fresh();
        symbolNames.put(id.serial, name);
        return id;
    }

    // Read-only diagnostics. Do not intern a subtraction or consume graph budget
    // while explaining an unsuccessful proof.
    private Polynomial snapshot(Id id) {
        Id root = id.root();
        if (root.literal != null) return Polynomial.constant(root.literal);
        return root.form != null ? root.form : Polynomial.atom(root.serial);
    }

    private String render(Polynomial polynomial) {
        if (polynomial.terms.isEmpty()) return "0";
        var parts = new ArrayList<>(polynomial.terms.entrySet());
        parts.sort(Comparator.<Map.Entry<List<Integer>, Integer>>comparingInt(
                part -> part.getKey().size()).reversed().thenComparing(part -> part.getKey().toString()));
        StringBuilder out = new StringBuilder();
        for (var part : parts) {
            int coefficient = part.getValue();
            if (out.length() != 0) out.append(coefficient < 0 ? " - " : " + ");
            else if (coefficient < 0) out.append('-');
            long magnitude = Math.abs((long) coefficient);
            var factors = new StringJoiner("*");
            if (magnitude != 1 || part.getKey().isEmpty()) factors.add(Long.toString(magnitude));
            for (int atom : part.getKey()) {
                factors.add(symbolNames.getOrDefault(atom, "e#" + atom));
            }
            out.append(factors);
        }
        return out.toString();
    }

    String describe(Id id) {
        return render(snapshot(id));
    }

    String explainEquality(Id left, Id right) {
        Polynomial a = snapshot(left);
        Polynomial b = snapshot(right);
        String goal = render(a) + " == " + render(b);
        if (left.constant() != null && right.constant() != null) return goal;
        Polynomial difference = a.add(b, true);
        if (difference == null) return goal + " | reduction budget exceeded";
        String reduced = "0 == " + render(difference);
        return goal.equals(reduced) ? goal : goal + " | reduced [" + reduced + "]";
    }

    Id literal(int n) {
        return literals.computeIfAbsent(n, k -> new Id(nextId++, k));
    }

    static boolean same(Id a, Id b) {
        // 两个未知值不构成相等证明。
        return a != null && b != null && a.root() == b.root();
    }

    // 同一种多项式只需记录一个句柄。合并以后旧句柄仍然能找到当前代表元。
    private final Map<Polynomial, Id> equivalents = new HashMap<>();

    private Polynomial form(Id id) {
        Id root = id.root();
        if (root.literal != null) return Polynomial.constant(root.literal);
        if (root.form == null) {
            // 输入、除法、取余以及超出展开预算的子树都当作不可拆分的原子。
            // 每个类有自己的编号，不能把所有未知项当作同一个符号。
            root.form = Polynomial.atom(root.serial);
            equivalents.put(root.form, root);
        }
        return root.form;
    }

    // 保留原始 e-node，同时把不同括号顺序、展开式、因式分解式归到同一类。
    // 超限时丢弃整次展开，后面的运算仍然可以把这个类当作一个整体。
    private Id normalize(Node node, Id owner) {
        Polynomial polynomial = switch (node.op) {
            case ADD, SUB -> form(node.left).add(form(node.right), node.op == Op.SUB);
            case MUL -> form(node.left).multiply(form(node.right));
            case DIV, REM -> null;
        };
        if (polynomial == null) return null;
        if (polynomial.terms.isEmpty()) return literal(0);
        if (polynomial.terms.size() == 1 && polynomial.terms.containsKey(List.of())) {
            return literal(polynomial.terms.get(List.of()));
        }
        owner.form = polynomial;
        return equivalents.putIfAbsent(polynomial, owner);
    }

    private boolean union(Id a, Id b) {
        a = a.root();
        b = b.root();
        if (a == b) {
            return false;
        }
        // 常量是这个 e-class 的分析结果。让常量做根，所有父项都能读到它。
        if (a.literal != null && b.literal != null) {
            throw new IllegalStateException("Conflicting integer constants");
        }
        if (b.literal != null || (a.literal == null && b.serial < a.serial)) {
            return union(b, a);
        }
        b.parent = a;
        a.members.addAll(b.members);
        b.members.clear();
        return true;
    }

    /**
     * 即使循环合流丢失了 x 的具体表达式，同一条 IR 的两次 x 仍是同一次读取。
     * 临时符号只允许导出常量，否则不同迭代的未知值会被误认为同一个值。
     */
    Id apply(Op op, Id left, Id right, boolean sameRead) {
        if (left == null || right == null) {
            if (!sameRead) {
                return null;
            }
            Id result = intern(new Node(op, placeholder, placeholder));
            return result != null && result.constant() != null ? result : null;
        }
        return intern(new Node(op, left, right));
    }

    private Id intern(Node raw) {
        Node node = raw.canonical();
        Id old = memo.get(node);
        if (old != null) {
            return old.root();
        }
        if (entries.size() >= MAX_NODES) {
            return null;
        }
        Id owner = new Id(nextId++, null);
        owner.members.add(node);
        entries.add(new Entry(node, owner));
        memo.put(node, owner);
        Id target = rewrite(node);
        if (target == null) target = normalize(node, owner);
        if (target != null && union(owner, target)) {
            rebuild();
        }
        return owner.root();
    }

    // 子类合并后，旧的两个父表达式可能变得相同，也可能出现新的常量或消去机会。
    // 每轮至少合并一对类才继续。规则只返回已有子类或常量，不生成更深的算术树。
    private void rebuild() {
        boolean changed;
        do {
            changed = false;
            memo.clear();
            for (Entry entry : entries) {
                Node key = entry.node.canonical();
                Id other = memo.putIfAbsent(key, entry.owner);
                if (other != null) {
                    changed |= union(entry.owner, other);
                }
                Id target = rewrite(key);
                if (target != null) {
                    changed |= union(entry.owner, target);
                }
            }
        } while (changed);
    }

    private Id rewrite(Node n) {
        Id a = n.left.root();
        Id b = n.right.root();
        Integer x = a.literal;
        Integer y = b.literal;
        // 调用方只为已证明除数非零的 DIV/REM 建图。这里也拒绝对零求值。
        if ((n.op == Op.DIV || n.op == Op.REM) && Integer.valueOf(0).equals(y)) {
            return null;
        }
        if (x != null && y != null) {
            // 使用 Java int 的截断除法、余数和溢出语义。
            return literal(switch (n.op) {
                case ADD -> x + y;
                case SUB -> x - y;
                case MUL -> x * y;
                case DIV -> x / y;
                case REM -> x % y;
            });
        }
        switch (n.op) {
            case ADD -> {
                if (a == literal(0)) return b;
                if (b == literal(0)) return a;
                Id rest = cancelSub(a, b);
                if (rest == null) rest = cancelSub(b, a);
                if (rest == null) rest = recompose(a, b);
                return rest != null ? rest : recompose(b, a);
            }
            case SUB -> {
                if (a == b) return literal(0);
                if (b == literal(0)) return a;
                // (p + q) - p = q，也能匹配同一类里的另一种等价写法。
                for (Node form : a.members) {
                    if (form.op == Op.ADD) {
                        if (same(form.left, b)) return form.right;
                        if (same(form.right, b)) return form.left;
                    }
                }
                // p - (p - q) = q，包含双重取负。
                for (Node form : b.members) {
                    if (form.op == Op.SUB && same(form.left, a)) return form.right;
                }
            }
            case MUL -> {
                if (a == literal(0) || b == literal(0)) return literal(0);
                if (a == literal(1)) return b;
                if (b == literal(1)) return a;
            }
            case DIV -> {
                if (a == b) return literal(1);
                if (b == literal(1)) return a;
            }
            case REM -> {
                if (a == b || b == literal(1) || b == literal(-1)) return literal(0);
            }
        }
        return null;
    }

    // (x / y) * y + x % y = x。建图前已排除零除数。
    // 必须匹配同一个被除数和除数，不能对截断除法直接使用分配律。
    private Id recompose(Id product, Id remainder) {
        for (Node rem : remainder.members) {
            if (rem.op != Op.REM) continue;
            for (Node mul : product.members) {
                if (mul.op != Op.MUL) continue;
                Id quotient;
                if (same(mul.left, rem.right)) quotient = mul.right;
                else if (same(mul.right, rem.right)) quotient = mul.left;
                else continue;
                for (Node div : quotient.root().members) {
                    if (div.op == Op.DIV && same(div.left, rem.left)
                            && same(div.right, rem.right)) {
                        return rem.left;
                    }
                }
            }
        }
        return null;
    }

    // (p - q) + q = p，包含 (-q) + q = 0。
    private Id cancelSub(Id difference, Id addend) {
        for (Node form : difference.members) {
            if (form.op == Op.SUB && same(form.right, addend)) {
                return form.left;
            }
        }
        return null;
    }
}
