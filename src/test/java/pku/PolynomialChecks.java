package pku;

import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

import java.math.BigInteger;

/** JDK-only regression checks for equality propagation, including Java int wraparound. */
public final class PolynomialChecks {
    private final IntEGraph graph = new IntEGraph();

    private Id mul(Id a, Id b) {
        return graph.apply(Op.MUL, a, b, false);
    }

    private Id times(int n, Id a) {
        return mul(graph.literal(n), a);
    }

    private static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
        System.out.println("PASS  " + message);
    }

    private void overlap() {
        Id x = graph.fresh(), y = graph.fresh(), z = graph.fresh();
        Id a = graph.fresh(), b = graph.fresh();
        // Create the goal before either hypothesis. No x*y*z node is supplied.
        Id az = mul(a, z), by = mul(b, y);
        graph.assumeEqual(mul(x, y), a);
        check(!IntEGraph.same(az, by), "one equation alone does not prove the goal");
        graph.assumeEqual(mul(x, z), b);
        check(IntEGraph.same(az, by), "existing a*z and b*y merge after both equations");

        Id w = graph.fresh(), c = graph.fresh();
        graph.assumeEqual(mul(y, w), c);
        check(IntEGraph.same(mul(az, w), mul(b, c)), "three equations imply a*z*w == b*c");

        var fork = graph.new Fork();
        fork.graph.assumeEqual(fork.copy(y), fork.graph.literal(0));
        check(fork.copy(az).constant() != null && fork.copy(az).constant() == 0,
                "derived equalities propagate inside a branch");
        check(az.constant() == null, "child branch assumptions stay local");
    }

    private void coefficients() {
        Id x = graph.fresh(), y = graph.fresh();
        graph.assumeEqual(times(-6, x), times(-6, y));
        check(IntEGraph.same(times(2, x), times(2, y)), "cancel the odd part of -6");
        check(IntEGraph.same(x, y) == !IntEGraph.OVERFLOW, "even cancellation follows the arithmetic mode");
        Id u = graph.fresh(), v = graph.fresh();
        graph.assumeEqual(times(3, u), times(3, v));
        check(IntEGraph.same(u, v), "an odd coefficient can be cancelled");

        Id a = graph.fresh(), b = graph.fresh();
        graph.assumeEqual(times(2, b), a);
        check(IntEGraph.same(times(Integer.MIN_VALUE, a), graph.literal(0)) == IntEGraph.OVERFLOW,
                "2*b == a annihilates MIN_VALUE*a only modulo 2^32");
        Id p = graph.fresh(), q = graph.fresh();
        graph.assumeEqual(times(Integer.MIN_VALUE, p), times(Integer.MIN_VALUE, q));
        check(IntEGraph.same(p, q) == !IntEGraph.OVERFLOW, "MIN_VALUE cancellation follows the arithmetic mode");

        Id z = graph.fresh();
        Id product = times(65536, times(65536, z));
        check(IntEGraph.same(product, graph.literal(0)) == IntEGraph.OVERFLOW, "large symbolic coefficient");
        if (!IntEGraph.OVERFLOW) {
            check(IntEGraph.same(product, mul(graph.literal(BigInteger.ONE.shiftLeft(32)), z)),
                    "retain the full coefficient for symbolic products");
        }
    }

    private Id add(Id a, Id b) {
        return graph.apply(Op.ADD, a, b, false);
    }

    private Id sub(Id a, Id b) {
        return graph.apply(Op.SUB, a, b, false);
    }

    private void cancellingProducts() {
        Id[] x = new Id[9];
        for (int i = 0; i < x.length; i++) x[i] = graph.fresh();
        // Four plus five symbols: 81 raw products, 25 terms after cancellation.
        // Different JVMs used to disagree depending on the iteration order of Map.copyOf.
        Id a = add(add(x[0], x[1]), add(x[2], x[3]));
        Id b = add(add(x[4], x[5]), add(add(x[6], x[7]), x[8]));
        Id difference = mul(add(a, b), sub(a, b));
        check(IntEGraph.same(difference, sub(mul(a, a), mul(b, b))),
                "count terms only after the cross products cancel");

        // The top-degree product vanishes modulo 2^32. Its presence during
        // multiplication must not discard the surviving lower-degree terms.
        Id t = x[0];
        for (int i = 0; i < 3; i++) t = mul(t, t);
        Id v = times(65536, t);
        check(IntEGraph.same(mul(add(v, x[1]), sub(v, x[1])),
                sub(graph.literal(0), mul(x[1], x[1]))) == IntEGraph.OVERFLOW,
                "ignore the degree of vanished terms only when their coefficients actually vanish");
    }

    private void repeatedFactors() {
        Id x = graph.fresh(), y = graph.fresh(), a = graph.fresh(), b = graph.fresh();
        graph.assumeEqual(mul(mul(x, x), y), a);
        graph.assumeEqual(mul(x, mul(y, y)), b);
        check(IntEGraph.same(mul(a, y), mul(b, x)), "overlap preserves factor multiplicities");
        check(!IntEGraph.same(a, b), "shared symbolic factors cannot be cancelled");
    }

    private void arithmetic() {
        Id one = graph.literal(1), min = graph.literal(Integer.MIN_VALUE);
        Id plus = add(graph.literal(Integer.MAX_VALUE), one);
        BigInteger expected = IntEGraph.OVERFLOW
                ? BigInteger.valueOf(Integer.MIN_VALUE) : BigInteger.ONE.shiftLeft(31);
        check(expected.equals(plus.exactConstant()), "MAX_VALUE + 1");
        check((plus.constant() != null) == IntEGraph.OVERFLOW, "int accessor never truncates");
        check(IntEGraph.same(plus, sub(graph.literal(0), min)), "negating MIN_VALUE");
        check(IntEGraph.same(plus, graph.apply(Op.DIV, min, graph.literal(-1), false)), "MIN_VALUE / -1");
        check(graph.apply(Op.DIV, graph.literal(-7), graph.literal(3), false).constant() == -2,
                "division truncates toward zero");
        check(graph.apply(Op.REM, graph.literal(-7), graph.literal(3), false).constant() == -1,
                "remainder follows the dividend");
        var fork = graph.new Fork();
        check(IntEGraph.same(fork.copy(plus), fork.graph.literal(expected)), "fork keeps exact constants");
        if (!IntEGraph.OVERFLOW) {
            Id wide = graph.literal(BigInteger.ONE.shiftLeft(4095));
            check(wide != null && graph.literal(BigInteger.ONE.shiftLeft(4096)) == null,
                    "literal budget is 4096 bits");
            Id large = mul(wide, wide);
            check(large != null && large.exactConstant() == null
                    && IntEGraph.same(sub(large, large), graph.literal(0)),
                    "oversized product stays symbolic");
            Id variable = graph.fresh();
            Id coefficient = mul(wide, variable);
            Id doubled = add(coefficient, coefficient);
            check(doubled != null && doubled.exactConstant() == null && !IntEGraph.same(coefficient, doubled),
                    "oversized coefficient does not wrap or saturate");
        }
    }

    public static void main(String[] args) {
        System.setProperty("pku.polynomial", "false");
        new PolynomialChecks().arithmetic();
        System.setProperty("pku.polynomial", "true");
        new PolynomialChecks().arithmetic();
        new PolynomialChecks().cancellingProducts();
        new PolynomialChecks().overlap();
        new PolynomialChecks().coefficients();
        new PolynomialChecks().repeatedFactors();
    }
}
