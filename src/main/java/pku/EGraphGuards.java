package pku;

import pascal.taie.ir.exp.ConditionExp.Op;
import pku.IntEGraph.Id;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Set;
import java.util.Map;

/**
 * 验证一条路径时附在 e-class 上的条件。只在当前路径中把单点改写成常量，
 * 不把 n == 0 之类的条件 union 进兄弟路径或调用者共享的图。
 */
final class EGraphGuards {
    private record Bounds(long lo, long hi) {}
    private static final Bounds ANY = new Bounds(Integer.MIN_VALUE, Integer.MAX_VALUE);
    private final Map<Id, Bounds> known = new HashMap<>();
    private record Exclusion(Id term, long value) {}
    // 例如 x != 0 在尚不知道正负时是区间中间的一个缺口。
    private final Set<Exclusion> excluded = new HashSet<>();
    private final IntEGraph graph;

    EGraphGuards(IntEGraph graph) {
        this.graph = graph;
        known.put(graph.inputLength, new Bounds(0, Integer.MAX_VALUE));
    }

    EGraphGuards copy() {
        var copy = new EGraphGuards(graph);
        copy.known.putAll(known);
        copy.excluded.addAll(excluded);
        return copy;
    }

    private Bounds bounds(Id term) {
        Integer c = term.constant();
        if (c != null) return new Bounds(c, c);
        return known.getOrDefault(term.root(), ANY);
    }

    Id simplify(Id term) {
        Bounds b = bounds(term);
        return b.lo == b.hi ? graph.literal((int) b.lo) : term;
    }

    // 把测试归一化为 term op 常数。false 边取反，常数在左边时交换方向。
    static Op negate(Op op) {
        return switch (op) {
            case EQ -> Op.NE;
            case NE -> Op.EQ;
            case LT -> Op.GE;
            case GE -> Op.LT;
            case LE -> Op.GT;
            case GT -> Op.LE;
        };
    }

    boolean assume(Id a, Op op, Id b) {
        if (IntEGraph.same(a, b)) return op == Op.EQ || op == Op.LE || op == Op.GE;
        if (b.constant() != null) return restrict(a, op, b.constant());
        if (a.constant() == null) return true; // 两边都未知时保留两条路径
        return restrict(b, switch (op) {
            case GT -> Op.LT;
            case GE -> Op.LE;
            case LT -> Op.GT;
            case LE -> Op.GE;
            default -> op;
        }, a.constant());
    }

    boolean proves(Id term, Op op, int value) {
        // 在副本上加上目标的否定，区间为空才说明原条件成立。
        return !copy().restrict(term, negate(op), value);
    }

    boolean restrict(Id term, Op op, long n) {
        Bounds b = bounds(term);
        long lo = b.lo, hi = b.hi;
        switch (op) {
            case EQ -> { lo = Math.max(lo, n); hi = Math.min(hi, n); }
            case NE -> excluded.add(new Exclusion(term.root(), n));
            case LE -> hi = Math.min(hi, n);
            case LT -> hi = Math.min(hi, n - 1);
            case GE -> lo = Math.max(lo, n);
            case GT -> lo = Math.max(lo, n + 1);
        }
        while (lo <= hi && excluded.contains(new Exclusion(term.root(), lo))) lo++;
        while (lo <= hi && excluded.contains(new Exclusion(term.root(), hi))) hi--;
        if (lo > hi) return false;
        known.put(term.root(), new Bounds(lo, hi));
        return true;
    }

    // 例如 n >= 0 且 n != 0 时，可证明 n - 1 >= 0。Java int 溢出时
    // 不能套用数学整数的单调性。只有两个端点都不越界才传播这个事实。
    void arithmetic(Id result, IntEGraph.Op op, Id a, Id b) {
        if (result.constant() != null) return;
        Bounds x = bounds(a), y = bounds(b);
        if (op != IntEGraph.Op.ADD && op != IntEGraph.Op.SUB) return;
        long lo = op == IntEGraph.Op.ADD ? x.lo + y.lo : x.lo - y.hi;
        long hi = op == IntEGraph.Op.ADD ? x.hi + y.hi : x.hi - y.lo;
        if (lo >= Integer.MIN_VALUE && hi <= Integer.MAX_VALUE) {
            restrict(result, Op.GE, lo);
            restrict(result, Op.LE, hi);
        }
    }
}
