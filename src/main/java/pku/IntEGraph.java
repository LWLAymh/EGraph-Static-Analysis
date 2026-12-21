package pku;

import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.StringJoiner;

/**
 * Lab A 的整数等式图。主分析的循环出口使用独立的新符号，分支条件用局部绑定表示。
 * 契约验证使用独立的证明图。只在证明图及其分支副本中合并局部假设。
 * 参考 egg 第 3、4 节。同余重建扫描全部节点，饱和匹配用反向索引定位受影响的父项。
 */
final class IntEGraph {

    // Keep the algebra independent of the IR frontend. MySolver maps Tai-e operators by name.
    enum Op { ADD, SUB, MUL, DIV, REM }

    // 达到预算时仍可复用已有项，新表达式退回原来的符号域。
    private static final int MAX_NODES = 1024;

    // 每个 JVM 只选一次算术语义，主分析、证明图以及分支副本都使用同一设置。
    static final boolean OVERFLOW = Boolean.getBoolean("pku.overflow");
    private static final int MAX_BITS = 4096;

    private static BigInteger arithmetic(BigInteger value) {
        return OVERFLOW ? BigInteger.valueOf(value.intValue()) : value;
    }

    private static boolean tooLarge(BigInteger value) {
        return value.abs().bitLength() > MAX_BITS;
    }

    private record Limits(int nodes, int rounds, int matches) {
        Limits {
            if (nodes < 0 || nodes > MAX_NODES / 2 || rounds < 1 || matches < 1) {
                throw new IllegalArgumentException("invalid saturation limits");
            }
        }
    }

    private final Limits limits;
    private final Saturation saturation;

    IntEGraph() {
        this(Boolean.parseBoolean(System.getProperty("pku.polynomial", "false")),
                new Limits(Integer.getInteger("pku.saturation.nodes", 384),
                        Integer.getInteger("pku.saturation.rounds", 8),
                        Integer.getInteger("pku.saturation.matches", 100000)));
    }

    private IntEGraph(boolean polynomial, Limits limits) {
        this.limits = limits;
        this.saturation = polynomial ? null : new Saturation();
    }

    /** 稳定句柄。合并只改变代表元，旧状态仍可用原句柄查询。 */
    static final class Id {
        private final int serial;
        private Id parent = this;
        private Polynomial form;
        private boolean loopSymbol;
        private final BigInteger literal;
        private final List<Node> members = new ArrayList<>();

        private Id(int serial, BigInteger literal) {
            this.serial = serial;
            this.literal = literal;
        }

        private Id root() {
            Id x = this;
            while (x.parent != x) {
                x.parent = x.parent.parent;
                x = x.parent;
            }
            return x;
        }

        boolean dependsOnLoop() {
            return root().loopSymbol;
        }

        BigInteger exactConstant() {
            return root().literal;
        }

        // 用于只接受 int 的接口（如有限计数器）。超过范围的常量不能截断。
        Integer constant() {
            BigInteger value = exactConstant();
            return value != null && value.bitLength() < Integer.SIZE ? value.intValue() : null;
        }
    }

    /**
     * 用稀疏多项式做等价类的额外索引。例：2*a*b + 3 对应 {[a,b]:2, []:3}。
     * 键中是按编号排序的原子，重复出现的因子保留，所以 a*a 与 a 不会混淆。
     * 默认使用数学整数。开启溢出模式后，每次合并系数都按 Java int 回绕。
     */
    private record Polynomial(Map<List<Integer>, BigInteger> terms) {
        private static final int MAX_TERMS = 32;
        private static final int MAX_DEGREE = 12;

        Polynomial {
            terms = Map.copyOf(terms);
        }

        static Polynomial constant(BigInteger n) {
            return new Polynomial(n.signum() == 0 ? Map.of() : Map.of(List.of(), n));
        }

        static Polynomial atom(int serial) {
            return new Polynomial(Map.of(List.of(serial), BigInteger.ONE));
        }

        // 合并同类项：a+a 与 2*a 得到同一个键值对。零系数必须移除。
        private static void collect(Map<List<Integer>, BigInteger> out,
                List<Integer> factors, BigInteger coefficient) {
            BigInteger value = arithmetic(out.getOrDefault(factors, BigInteger.ZERO).add(coefficient));
            if (value.signum() == 0) out.remove(factors);
            else out.put(factors, value);
        }

        // 先合并同类项再检查预算，避免中途抵消的项让结果依赖哈希表遍历顺序。
        // 每个输入系数至多 MAX_BITS 位，单次乘法至多产生 MAX_TERMS² 个乘积。
        private static Polynomial finish(Map<List<Integer>, BigInteger> out) {
            if (out.size() > MAX_TERMS) return null;
            for (var term : out.entrySet()) {
                if (term.getKey().size() > MAX_DEGREE || tooLarge(term.getValue())) return null;
            }
            return new Polynomial(out);
        }

        Polynomial add(Polynomial other, boolean subtract) {
            var out = new HashMap<>(terms);
            other.terms.forEach((key, value) ->
                    collect(out, key, subtract ? value.negate() : value));
            return finish(out);
        }

        Polynomial scale(BigInteger factor) {
            if (factor.equals(BigInteger.ONE)) return this;
            var out = new HashMap<List<Integer>, BigInteger>();
            terms.forEach((term, coefficient) -> collect(out, term, coefficient.multiply(factor)));
            return finish(out);
        }

        Polynomial timesTerm(List<Integer> factors, BigInteger coefficient) {
            if (factors.isEmpty()) return scale(coefficient);
            return multiply(new Polynomial(Map.of(factors, coefficient)));
        }

        BigInteger constantValue() {
            if (terms.isEmpty()) return BigInteger.ZERO;
            return terms.size() == 1 ? terms.get(List.of()) : null;
        }

        Polynomial multiply(Polynomial other) {
            var out = new HashMap<List<Integer>, BigInteger>();
            for (var a : terms.entrySet()) {
                for (var b : other.terms.entrySet()) {
                    var factors = new ArrayList<>(a.getKey());
                    factors.addAll(b.getKey());
                    factors.sort(Integer::compare);
                    collect(out, List.copyOf(factors), a.getValue().multiply(b.getValue()));
                }
            }
            return finish(out);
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
    private boolean graphLimitReported;
    private final Map<BigInteger, Id> literals = new HashMap<>();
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

    Id loopSymbol(String name) {
        Id id = fresh(name);
        id.loopSymbol = true;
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
        parts.sort(Comparator.<Map.Entry<List<Integer>, BigInteger>>comparingInt(
                part -> part.getKey().size()).reversed().thenComparing(part -> part.getKey().toString()));
        StringBuilder out = new StringBuilder();
        for (var part : parts) {
            BigInteger coefficient = part.getValue();
            if (out.length() != 0) out.append(coefficient.signum() < 0 ? " - " : " + ");
            else if (coefficient.signum() < 0) out.append('-');
            BigInteger magnitude = coefficient.abs();
            var factors = new StringJoiner("*");
            if (!magnitude.equals(BigInteger.ONE) || part.getKey().isEmpty()) factors.add(magnitude.toString());
            for (int atom : part.getKey()) {
                factors.add(symbolNames.getOrDefault(atom, "e#" + atom));
            }
            out.append(factors);
        }
        return out.toString();
    }

    // 纯模式的诊断也只读取 E-node，限制展开深度以处理有环的等价类。
    private String expression(Id id, int depth) {
        Id root = id.root();
        if (root.literal != null) return root.literal.toString();
        String name = symbolNames.get(root.serial);
        if (name != null) return name;
        if (depth > 0) {
            for (Node n : root.members) {
                if (same(root, n.left) || same(root, n.right)) continue;
                String op = switch (n.op) {
                    case ADD -> "+";
                    case SUB -> "-";
                    case MUL -> "*";
                    case DIV -> "/";
                    case REM -> "%";
                };
                return "(" + expression(n.left, depth - 1) + " " + op + " "
                        + expression(n.right, depth - 1) + ")";
            }
        }
        return "e#" + root.serial;
    }

    String describe(Id id) {
        return saturation == null ? render(snapshot(id)) : expression(id, 6);
    }

    String explainEquality(Id left, Id right) {
        if (saturation != null) return describe(left) + " == " + describe(right);
        Polynomial a = snapshot(left);
        Polynomial b = snapshot(right);
        String goal = render(a) + " == " + render(b);
        if (left.exactConstant() != null && right.exactConstant() != null) return goal;
        Polynomial difference = a.add(b, true);
        if (difference == null) return goal + " | reduction budget exceeded";
        String reduced = "0 == " + render(reduce(difference));
        return goal.equals(reduced) ? goal : goal + " | reduced [" + reduced + "]";
    }

    Id literal(int n) {
        return literal(BigInteger.valueOf(n));
    }

    Id literal(BigInteger n) {
        BigInteger value = arithmetic(n);
        if (tooLarge(value)) return null;
        return literals.computeIfAbsent(value, k -> new Id(nextId++, k));
    }

    static boolean same(Id a, Id b) {
        // 两个未知值不构成相等证明。
        return a != null && b != null && a.root() == b.root();
    }

    // 同一种多项式只需记录一个句柄。合并以后旧句柄仍然能找到当前代表元。
    private final Map<Polynomial, Id> equivalents = new LinkedHashMap<>();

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
        polynomial = reduce(polynomial);
        BigInteger constant = polynomial.constantValue();
        if (constant != null) return literal(constant);
        owner.form = polynomial;
        return equivalents.putIfAbsent(polynomial, owner);
    }

    // 每条规则保存一个已知为零的多项式。其主项按总次数、符号编号排序，
    // 乘上同一个单项式后次序不变。主系数按当前算术语义归一化。
    private record PolynomialRule(Polynomial difference, List<Integer> pivot, BigInteger leading) {
        private static final BigInteger WORD = BigInteger.ONE.shiftLeft(Integer.SIZE);

        private static int compareTerms(List<Integer> a, List<Integer> b) {
            int order = Integer.compare(a.size(), b.size());
            for (int i = 0; order == 0 && i < a.size(); i++) {
                order = Integer.compare(a.get(i), b.get(i));
            }
            return order;
        }

        static PolynomialRule of(Polynomial diff) {
            var pivot = diff.terms.keySet().stream().max(PolynomialRule::compareTerms).orElseThrow();
            BigInteger coefficient = diff.terms.get(pivot);
            if (OVERFLOW) {
                // 模 2^32 只有奇数可逆。主系数为 2^k * odd 时只约去奇数部分。
                int k = coefficient.getLowestSetBit();
                BigInteger unit = coefficient.shiftRight(k).modInverse(WORD);
                return new PolynomialRule(diff.scale(unit), pivot, BigInteger.ONE.shiftLeft(k));
            }

            // 整数等式可以除以所有系数的公因数，保留未知符号因子。
            // 例如 6*x=6*y 可约为 x=y，而 2*x=y 必须保留系数 2。
            BigInteger divisor = coefficient.abs();
            for (var value : diff.terms.values()) divisor = divisor.gcd(value);
            if (coefficient.signum() < 0) divisor = divisor.negate();
            if (divisor.equals(BigInteger.ONE)) return new PolynomialRule(diff, pivot, coefficient);
            var out = new HashMap<List<Integer>, BigInteger>();
            for (var term : diff.terms.entrySet()) out.put(term.getKey(), term.getValue().divide(divisor));
            return new PolynomialRule(new Polynomial(out), pivot, coefficient.divide(divisor));
        }

        private List<Integer> remainingFactors(List<Integer> term) {
            if (term.size() == pivot.size()) return term.equals(pivot) ? List.of() : null;
            var rest = new ArrayList<Integer>(term.size() - pivot.size());
            int i = 0;
            for (int factor : term) {
                if (i < pivot.size() && factor == pivot.get(i)) i++;
                else rest.add(factor);
            }
            return i == pivot.size() ? List.copyOf(rest) : null;
        }

        Polynomial reduce(Polynomial p) {
            var terms = new ArrayList<>(p.terms.keySet());
            terms.sort((a, b) -> compareTerms(b, a));
            for (var term : terms) {
                if (term.size() < pivot.size()) break;
                // 减去整倍数，留下 [0, leading) 范围内的余数。模模式的 leading 为 2 的幂。
                BigInteger coefficient = p.terms.get(term);
                BigInteger times = leading.equals(BigInteger.ONE) ? coefficient
                        : coefficient.subtract(coefficient.mod(leading)).divide(leading);
                if (times.signum() == 0) continue;
                var rest = remainingFactors(term);
                if (rest == null) continue;
                var multiple = difference.timesTerm(rest, times);
                if (multiple == null) continue;
                var reduced = p.add(multiple, true);
                if (reduced != null) return reduced;
            }
            return p;
        }

        // 两条规则可同时改写同一个单项式时，两种结果必然相等。
        // 例如 z*(x*y-a) - y*(x*z-b) == 0。无须先在程序中看到 x*y*z。
        Polynomial overlap(PolynomialRule other) {
            var leftOnly = new ArrayList<Integer>();
            var rightOnly = new ArrayList<>(other.pivot);
            for (Integer atom : pivot) {
                if (!rightOnly.remove(atom)) leftOnly.add(atom);
            }
            if (leftOnly.size() == pivot.size() ||
                    pivot.size() + rightOnly.size() > Polynomial.MAX_DEGREE) return null;
            // 把两侧主系数对齐为最小公倍数，随后相减消去相同的主项。
            BigInteger common = leading.gcd(other.leading);
            var left = difference.timesTerm(rightOnly, other.leading.divide(common));
            var right = other.difference.timesTerm(leftOnly, leading.divide(common));
            return left == null || right == null ? null : left.add(right, true);
        }
    }

    private static final int MAX_RULES = 64;
    private static final int MAX_PAIRS = 256;
    private static final int MAX_REDUCTIONS = 32;
    private final List<PolynomialRule> rules = new ArrayList<>();
    private int pairsLeft = MAX_PAIRS;

    private Polynomial reduce(Polynomial p) {
        int remaining = MAX_REDUCTIONS;
        while (!rules.isEmpty()) {
            Polynomial before = p;
            for (PolynomialRule rule : rules) {
                Polynomial next = rule.reduce(p);
                if (next != p && --remaining == 0) return next;
                p = next;
            }
            if (p == before) break;
        }
        return p;
    }

    // 保留每条可证明的差式，派生式也能与旧规则继续组合。预算耗尽时停止
    // 增加规则，已有规则仍然有效，不能把尚未证明的目标当作已证明。
    private void learn(Polynomial difference) {
        var pending = new ArrayDeque<Polynomial>();
        pending.add(difference);
        while (!pending.isEmpty() && rules.size() < MAX_RULES) {
            var diff = reduce(pending.remove());
            if (diff.terms.isEmpty()) continue;
            if (diff.constantValue() != null) {
                throw new IllegalArgumentException("inconsistent equality 0 == " + render(diff));
            }
            var next = PolynomialRule.of(diff);
            if (rules.contains(next)) continue;
            // 仅在模运算下，乘 2^32 / leading 才能让偶系数主项消失。
            if (OVERFLOW && !next.leading.equals(BigInteger.ONE)) {
                pending.add(next.difference.scale(PolynomialRule.WORD.divide(next.leading)));
            }
            for (var previous : rules) {
                if (pairsLeft == 0) break;
                pairsLeft--;
                var consequence = next.overlap(previous);
                if (consequence != null && !consequence.terms.isEmpty()) pending.add(consequence);
            }
            rules.add(next);
        }
    }

    // 新规则也适用于早已创建的项。重建多项式索引并合并相同键，
    // 再由 rebuild 把这些合并传播到普通 E-node 的父节点。
    private void reindexPolynomials() {
        var index = new LinkedHashMap<Polynomial, Id>();
        for (var entry : equivalents.entrySet()) {
            var key = reduce(entry.getKey());
            Id id = entry.getValue();
            BigInteger constant = key.constantValue();
            Id other = constant == null ? index.putIfAbsent(key, id) : literal(constant);
            if (other != null) union(id, other);
        }
        equivalents.clear();
        equivalents.putAll(index);
    }

    // 契约假设只在独立证明图中成立。循环出口只允许使用独立的新符号。
    void assumeEqual(Id left, Id right) {
        if (same(left, right)) return;
        if (saturation != null) {
            union(left, right);
            rebuild();
            saturation.run();
            return;
        }
        var diff = form(left).add(form(right), true);
        int previous = rules.size();
        if (diff != null) learn(diff);
        union(left, right);
        if (rules.size() != previous) reindexPolynomials();
        rebuild();
    }

    // 仅在分支引入新的等式时复制图。旧句柄映射到副本的代表元，
    // 因而某条边的 union 和 rebuild 不会改变兄弟路径上的局部变量或入口快照。
    final class Fork {
        final IntEGraph graph = new IntEGraph(saturation == null, limits);
        private final Map<Id, Id> copies = new HashMap<>();

        Fork() {
            graph.nextId = nextId;
            graph.graphLimitReported = graphLimitReported;
            copies.put(inputLength, graph.inputLength);
            copies.put(placeholder, graph.placeholder);
            if (saturation == null) {
                graph.rules.addAll(rules);
                graph.pairsLeft = pairsLeft;
                equivalents.forEach((p, id) -> graph.equivalents.put(p, copy(id)));
            } else {
                graph.saturation.generated = saturation.generated;
                graph.saturation.matches = saturation.matches;
                graph.saturation.stopped = saturation.stopped;
                graph.saturation.reported = saturation.reported;
                // 同一顺序复制 entries，保留被轮数上限推迟到下一次的工作。
                graph.saturation.dirty.or(saturation.dirty);
            }
            graph.symbolNames.putAll(symbolNames);
            literals.forEach((n, id) -> graph.literals.put(n, copy(id)));
            for (Entry e : entries) {
                Node n = new Node(e.node.op, copy(e.node.left), copy(e.node.right)).canonical();
                Id owner = copy(e.owner);
                owner.members.add(n);
                if (graph.saturation != null) graph.saturation.watch(n, graph.entries.size());
                graph.entries.add(new Entry(n, owner));
                graph.memo.put(n, owner);
            }
        }

        Id copy(Id id) {
            return copies.computeIfAbsent(id.root(), root -> {
                Id clone = new Id(root.serial, root.literal);
                clone.loopSymbol = root.loopSymbol;
                clone.form = root.form; // 不可变多项式可以共享
                return clone;
            });
        }
    }

    private boolean union(Id a, Id b) {
        a = a.root();
        b = b.root();
        if (a == b) {
            return false;
        }
        // 常量是这个 e-class 的分析结果。让常量做根，所有父项都能读到它。
        if (a.literal != null && b.literal != null) {
            throw new IllegalArgumentException("conflicting integer constants");
        }
        if (b.literal != null || (a.literal == null && b.serial < a.serial)) {
            return union(b, a);
        }
        b.parent = a;
        a.members.addAll(b.members);
        b.members.clear();
        if (saturation != null) saturation.merged(a, b);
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
            return result != null && result.exactConstant() != null ? result : null;
        }
        return intern(new Node(op, left, right));
    }

    private Id intern(Node raw) {
        Node node = raw.canonical();
        Id old = memo.get(node);
        if (old != null) {
            return old.root();
        }
        if (entries.size() >= MAX_NODES) return rewriteAtLimit(node);
        Id owner = insert(node);
        Id target = rewrite(node);
        if (target == null && saturation == null) target = normalize(node, owner);
        if (target != null && union(owner, target)) rebuild();
        if (saturation != null) saturation.run();
        return owner.root();
    }

    // 原始表达式和饱和生成的项共享硬上限。即使无法新增二元节点，
    // 仍可折叠常量，或用 x-x、(x+y)-x 等规则直接返回已有等价类。
    private Id rewriteAtLimit(Node node) {
        if (!graphLimitReported) {
            System.out.println("GRAPH_LIMIT nodes entries=" + entries.size());
            graphLimitReported = true;
        }
        Id target = rewrite(node);
        return target == null ? null : target.root();
    }

    private Id insert(Node node) {
        Id owner = new Id(nextId++, null);
        owner.loopSymbol = node.left.dependsOnLoop() || node.right.dependsOnLoop();
        owner.members.add(node);
        if (saturation != null && !saturation.stopped) {
            saturation.watch(node, entries.size());
            saturation.dirty.set(entries.size());
        }
        entries.add(new Entry(node, owner));
        memo.put(node, owner);
        return owner;
    }

    // 纯 E-graph 模式。每轮只匹配上次以来新增或受合并影响的节点，
    // 先收集等式，再统一 union 和 rebuild，使匹配期间的成员列表保持稳定。
    private final class Saturation {
        private record Equality(Id left, Id right) {}

        private final List<Equality> pending = new ArrayList<>();
        // 按 entries 的稳定编号去重并按插入顺序匹配，预算用尽前无需反复检查无关节点。
        private final Map<Id, BitSet> parents = new HashMap<>();
        private BitSet dirty = new BitSet();

        private void watch(Node n, int index) {
            if (stopped) return;
            parents.computeIfAbsent(n.left.root(), k -> new BitSet()).set(index);
            parents.computeIfAbsent(n.right.root(), k -> new BitSet()).set(index);
        }

        private void merged(Id winner, Id loser) {
            if (stopped) return;
            BitSet old = parents.remove(loser);
            if (old != null) parents.computeIfAbsent(winner, k -> new BitSet()).or(old);
            BitSet direct = parents.get(winner);
            if (direct == null) return;
            dirty.or(direct);
            // 现有规则最多查看两层子项。如 x == y 能让 x*u + y*v 得到
            // 公共因子，两个乘法本身却不会合并，故还需要唤醒它们的父节点。
            for (int i = direct.nextSetBit(0); i >= 0; i = direct.nextSetBit(i + 1)) {
                BitSet above = parents.get(entries.get(i).owner.root());
                if (above != null) dirty.or(above);
            }
        }

        private int generated;
        private int matches;
        private boolean stopped;
        private boolean reported;

        private void limit(String reason, boolean stopGraph) {
            stopped |= stopGraph;
            if (!reported) {
                System.out.println("SATURATION_LIMIT " + reason + " generated=" + generated
                        + " matches=" + matches);
                reported = true;
            }
        }

        private boolean tick() {
            if (stopped) return false;
            if (matches >= limits.matches) {
                limit("matches", true);
                return false;
            }
            matches++;
            return true;
        }

        // 先查已有项。专门限制重写产生的新节点，为之后的 IR 指令保留空间。
        private Id make(Op op, Id a, Id b) {
            if (a == null || b == null || stopped) return null;
            Node node = new Node(op, a, b).canonical();
            Id existing = memo.get(node);
            if (existing != null) return existing.root();
            if (entries.size() >= MAX_NODES) {
                stopped = true;
                return rewriteAtLimit(node);
            }
            if (generated >= limits.nodes) {
                limit("nodes", true);
                return null;
            }
            generated++;
            return insert(node);
        }

        private void equate(Id owner, Id value) {
            if (value != null && !same(owner, value)) pending.add(new Equality(owner, value));
        }

        private boolean useful(Id owner, Node n) {
            // 跳过 0+x、1*x 等已折叠到子节点的自环，避免无限插入恒等元。
            return !same(owner, n.left) && !same(owner, n.right);
        }

        private void expand(Id owner, Op op, Id a, Id b) {
            if (b.exactConstant() != null) return;
            for (Node child : b.members) {
                if (!tick()) return;
                if (!useful(b, child)) continue;
                Id x = child.left.root(), y = child.right.root();
                if (child.op == op) {
                    // a op (x op y) = (a op x) op y = (a op y) op x
                    equate(owner, make(op, make(op, a, x), y));
                    equate(owner, make(op, make(op, a, y), x));
                } else if (op == Op.MUL && (child.op == Op.ADD || child.op == Op.SUB)) {
                    // a*(x ± y) = a*x ± a*y
                    equate(owner, make(child.op, make(Op.MUL, a, x), make(Op.MUL, a, y)));
                }
            }
        }

        // x*y ± x*z = x*(y ± z)，匹配四种公共因子位置，绝不约去未知因子。
        private void factor(Id owner, Op op, Id a, Id b) {
            if (a.exactConstant() != null || b.exactConstant() != null) return;
            for (Node u : a.members) {
                if (!tick()) return;
                if (u.op != Op.MUL || !useful(a, u)) continue;
                for (Node v : b.members) {
                    if (!tick()) return;
                    if (v.op != Op.MUL || !useful(b, v)) continue;
                    Id l = u.left.root(), r = u.right.root();
                    Id x = v.left.root(), y = v.right.root();
                    if (l == x) equate(owner, make(Op.MUL, l, make(op, r, y)));
                    else if (l == y) equate(owner, make(Op.MUL, l, make(op, r, x)));
                    else if (r == x) equate(owner, make(Op.MUL, r, make(op, l, y)));
                    else if (r == y) equate(owner, make(Op.MUL, r, make(op, l, x)));
                }
            }
        }

        // -(x-y) = y-x，-(x+y) = (-x)+(-y)。即使 x-y 是某个类的
        // 非代表表达式，也能通过成员列表匹配它，不需要对多项式做归一化。
        private void negate(Id owner, Id arg) {
            if (arg.exactConstant() != null) return;
            for (Node child : arg.members) {
                if (!tick()) return;
                if (!useful(arg, child)) continue;
                Id x = child.left.root(), y = child.right.root();
                if (child.op == Op.SUB) {
                    equate(owner, make(Op.SUB, y, x));
                } else if (child.op == Op.ADD) {
                    equate(owner, make(Op.ADD, make(Op.SUB, literal(0), x),
                            make(Op.SUB, literal(0), y)));
                }
            }
        }

        private void match(Entry entry) {
            Id owner = entry.owner.root();
            Node n = entry.node.canonical();
            if (owner.exactConstant() != null || !useful(owner, n)) return;
            Id a = n.left, b = n.right;
            if (n.op == Op.ADD || n.op == Op.MUL) {
                expand(owner, n.op, a, b);
                if (a != b) expand(owner, n.op, b, a);
            }
            if (n.op == Op.ADD || n.op == Op.SUB) factor(owner, n.op, a, b);
            switch (n.op) {
                case ADD -> {
                    if (a == b) equate(owner, make(Op.MUL, literal(2), a));
                }
                case SUB -> {
                    if (a == literal(0)) negate(owner, b);
                    else equate(owner, make(Op.ADD, a, make(Op.SUB, literal(0), b)));
                }
                case MUL -> {
                    if (a == literal(-1)) equate(owner, make(Op.SUB, literal(0), b));
                    if (b == literal(-1)) equate(owner, make(Op.SUB, literal(0), a));
                }
                default -> { } // 除法和余数只使用原有的受保护规则
            }
        }

        void run() {
            if (stopped) return;
            for (int round = 0; round < limits.rounds; round++) {
                if (dirty.isEmpty()) return;
                BitSet roundWork = dirty;
                dirty = new BitSet();
                int size = entries.size();
                for (int i = roundWork.nextSetBit(0); i >= 0 && tick(); i = roundWork.nextSetBit(i + 1)) {
                    match(entries.get(i));
                }
                boolean changed = entries.size() != size;
                for (var eq : pending) changed |= union(eq.left, eq.right);
                pending.clear();
                if (!changed) return;
                rebuild();
                if (stopped) return;
            }
            // 轮数限制只结束本次饱和。后续 IR 新项仍可在剩余总预算内参与匹配。
            if (!dirty.isEmpty()) limit("rounds", false);
        }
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
        BigInteger x = a.literal;
        BigInteger y = b.literal;
        // 调用方只为已证明除数非零的 DIV/REM 建图。这里也拒绝对零求值。
        if ((n.op == Op.DIV || n.op == Op.REM) && BigInteger.ZERO.equals(y)) {
            return null;
        }
        if (x != null && y != null) {
            // divide 向零截断，remainder 与被除数同号。literal 统一处理回绕与位数预算。
            return literal(switch (n.op) {
                case ADD -> x.add(y);
                case SUB -> x.subtract(y);
                case MUL -> x.multiply(y);
                case DIV -> x.divide(y);
                case REM -> x.remainder(y);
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
