package pku;

import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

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
        check(IntEGraph.same(times(2, x), times(2, y)), "cancel only the odd part of -6");
        check(!IntEGraph.same(x, y), "an even coefficient cannot be cancelled");
        graph.assumeEqual(times(3, x), times(3, y));
        check(IntEGraph.same(x, y), "an odd coefficient can be cancelled");

        Id a = graph.fresh(), b = graph.fresh();
        graph.assumeEqual(times(2, b), a);
        check(IntEGraph.same(times(Integer.MIN_VALUE, a), graph.literal(0)),
                "2*b == a implies MIN_VALUE*a == 0");
        Id p = graph.fresh(), q = graph.fresh();
        graph.assumeEqual(times(Integer.MIN_VALUE, p), times(Integer.MIN_VALUE, q));
        check(!IntEGraph.same(p, q), "MIN_VALUE does not imply equality of its operands");
    }

    private void repeatedFactors() {
        Id x = graph.fresh(), y = graph.fresh(), a = graph.fresh(), b = graph.fresh();
        graph.assumeEqual(mul(mul(x, x), y), a);
        graph.assumeEqual(mul(x, mul(y, y)), b);
        check(IntEGraph.same(mul(a, y), mul(b, x)), "overlap preserves factor multiplicities");
        check(!IntEGraph.same(a, b), "shared symbolic factors cannot be cancelled");
    }

    public static void main(String[] args) {
        System.setProperty("pku.polynomial", "true");
        new PolynomialChecks().overlap();
        new PolynomialChecks().coefficients();
        new PolynomialChecks().repeatedFactors();
    }
}
