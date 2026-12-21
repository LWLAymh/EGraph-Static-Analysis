package pku;

import java.math.BigInteger;
import pascal.taie.ir.exp.ConditionExp;
import pku.IntEGraph.Op;

/**
 * Closed intervals plus a separate sign mask, which can exclude zero.
 * In mathematical mode endpoints beyond our precision budget widen outwards
 * to infinity. They must never become a spurious singleton at an int limit.
 */
record IntRange(long lo, long hi) {
    // Two finite endpoints can be added in long without overflowing.
    private static final int ENDPOINT_BITS = 61;
    private static final long INF = 1L << ENDPOINT_BITS;
    private static final long MIN = IntEGraph.OVERFLOW ? Integer.MIN_VALUE : -INF;
    private static final long MAX = IntEGraph.OVERFLOW ? Integer.MAX_VALUE : INF;
    static final IntRange ANY = new IntRange(MIN, MAX);
    // An actual Java array length is bounded even when arithmetic is unbounded.
    static final IntRange NONNEGATIVE = new IntRange(0, Integer.MAX_VALUE);

    static IntRange point(int n) {
        return new IntRange(n, n);
    }

    static IntRange point(BigInteger n) {
        if (n.abs().bitLength() <= ENDPOINT_BITS) return new IntRange(n.longValue(), n.longValue());
        return n.signum() < 0 ? new IntRange(-INF, -INF + 1) : new IntRange(INF - 1, INF);
    }

    static IntRange forSign(int mask) {
        if (mask == 0) return ANY; // References and bottom have no numeric component.
        long low = (mask & 2) != 0 ? MIN : (mask & 1) != 0 ? 0 : 1;
        long high = (mask & 4) != 0 ? MAX : (mask & 1) != 0 ? 0 : -1;
        return new IntRange(low, high);
    }

    int signs() {
        return (lo < 0 ? 2 : 0) | (hi > 0 ? 4 : 0) | (lo <= 0 && hi >= 0 ? 1 : 0);
    }

    IntRange intersect(IntRange other) {
        long l = Math.max(lo, other.lo), h = Math.min(hi, other.hi);
        return l > h ? null : new IntRange(l, h);
    }

    // 小范围保持逐点精度，其余外扩到 2 的幂，保证循环上的扩张最终停止。
    private static long ceiling(long n) {
        if (n < -16) return -Long.highestOneBit(-n);
        return n <= 16 ? n : Long.highestOneBit(n - 1) << 1;
    }

    IntRange join(IntRange other) {
        long low = other.lo >= lo ? lo : Math.max(MIN, -ceiling(-other.lo));
        long high = other.hi <= hi ? hi : Math.min(MAX, ceiling(other.hi));
        return new IntRange(low, high);
    }

    // 仅在模拟 Java 回绕时，可能溢出的非单点区间才需要放宽到所有符号。
    // 单点按 int 计算，也覆盖 MIN_VALUE / -1。
    IntRange apply(Op op, IntRange b) {
        if ((op == Op.DIV || op == Op.REM) && b.lo == 0 && b.hi == 0) return null;
        if (IntEGraph.OVERFLOW && lo == hi && b.lo == b.hi) {
            int x = (int) lo, y = (int) b.lo;
            return point(switch (op) {
                case ADD -> x + y;
                case SUB -> x - y;
                case MUL -> x * y;
                case DIV -> x / y;
                case REM -> x % y;
            });
        }
        return switch (op) {
            case ADD -> checked(sum(lo, b.lo), sum(hi, b.hi));
            case SUB -> checked(sum(lo, -b.hi), sum(hi, -b.lo));
            case MUL -> extremes(product(lo, b.lo), product(lo, b.hi),
                    product(hi, b.lo), product(hi, b.hi));
            case DIV -> {
                // 正常返回路径排除了 0，跨零时两侧都要考虑 -1 和 1。
                if (IntEGraph.OVERFLOW && lo == Integer.MIN_VALUE && b.lo <= -1 && b.hi >= -1) yield null;
                if (b.lo < 0 && b.hi > 0) yield ANY;
                long low = b.lo == 0 ? 1 : b.lo;
                long high = b.hi == 0 ? -1 : b.hi;
                yield extremes(quotient(lo, low), quotient(lo, high),
                        quotient(hi, low), quotient(hi, high));
            }
            case REM -> {
                if (lo == hi && b.lo == b.hi) yield new IntRange(lo % b.lo, lo % b.lo);
                long bound = Math.max(Math.abs(b.lo), Math.abs(b.hi));
                long limit = bound == INF ? INF : bound - 1;
                yield new IntRange(Math.max(-limit, Math.min(0, lo)), Math.min(limit, Math.max(0, hi)));
            }
        };
    }

    private static long sum(long a, long b) {
        if (Math.abs(a) == INF) return a;
        if (Math.abs(b) == INF) return b;
        return a + b;
    }

    private static long product(long a, long b) {
        if (a == 0 || b == 0) return 0;
        if (Math.abs(a) > INF / Math.abs(b)) return (a < 0) == (b < 0) ? INF : -INF;
        return a * b;
    }

    private static long quotient(long a, long b) {
        if (Math.abs(b) == INF) return 0;
        if (Math.abs(a) == INF) return b < 0 ? -a : a;
        return a / b;
    }

    private static IntRange extremes(long a, long b, long c, long d) {
        return checked(Math.min(Math.min(a, b), Math.min(c, d)), Math.max(Math.max(a, b), Math.max(c, d)));
    }

    private static IntRange checked(long min, long max) {
        if (IntEGraph.OVERFLOW) {
            return min < MIN || max > MAX ? null : new IntRange(min, max);
        }
        // 无穷端点只作外界。例如极大的正数属于 [INF-1, +∞)，不能把它当作 INF-1。
        return new IntRange(Math.max(-INF, Math.min(min, INF - 1)),
                Math.min(INF, Math.max(max, -INF + 1)));
    }

    // 给定比较是否成立以及左右位置，求当前操作数的可能区间。
    IntRange refine(ConditionExp.Op op, boolean truth, boolean onLeft, IntRange other) {
        long l = lo, h = hi;
        switch (op) {
            case EQ, NE -> {
                if ((op == ConditionExp.Op.EQ) == truth) return intersect(other);
                if (other.lo == other.hi) {
                    if (l == other.lo) l++;
                    if (h == other.hi) h--;
                }
            }
            case LT, LE, GT, GE -> {
                boolean less = op == ConditionExp.Op.LT || op == ConditionExp.Op.LE;
                boolean strict = op == ConditionExp.Op.LT || op == ConditionExp.Op.GT;
                int delta = strict == truth ? 1 : 0;
                if ((less == onLeft) == truth) {
                    if (other.hi != INF) h = Math.min(h, other.hi - delta);
                } else if (other.lo != -INF) {
                    l = Math.max(l, other.lo + delta);
                }
            }
        }
        return l > h ? null : checked(l, h);
    }
}
