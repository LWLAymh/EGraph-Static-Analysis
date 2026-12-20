package pku;

import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

/** Run in a standalone JVM. Each graph reads its configuration once. */
public final class SaturationChecks {
    private static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
        System.out.println("PASS  " + message);
    }

    private static Id op(IntEGraph g, Op op, Id a, Id b) {
        return g.apply(op, a, b, false);
    }

    private static void structural() {
        var g = new IntEGraph();
        Id x = g.fresh(), y = g.fresh(), z = g.fresh();
        for (Op op : new Op[]{Op.ADD, Op.MUL}) {
            Id xy = op(g, op, x, y);
            check(IntEGraph.same(xy, op(g, op, y, x)), op + " commutativity");
            check(IntEGraph.same(op(g, op, xy, z), op(g, op, y, op(g, op, x, z))),
                    op + " associativity");
        }
        Id lhs = op(g, Op.MUL, x, op(g, Op.ADD, y, z));
        Id rhs = op(g, Op.ADD, op(g, Op.MUL, z, x), op(g, Op.MUL, x, y));
        check(IntEGraph.same(lhs, rhs), "distribution");
        Id zero = g.literal(0), one = g.literal(1);
        Id minus = op(g, Op.SUB, zero, op(g, Op.SUB, x, one));
        check(IntEGraph.same(minus, op(g, Op.ADD, one, op(g, Op.SUB, zero, x))),
                "negation of a difference");
        g.assumeEqual(op(g, Op.MUL, x, y), op(g, Op.MUL, z, y));
        check(!IntEGraph.same(x, z), "unknown factors cannot be cancelled");
    }

    private static void modes(boolean polynomial) {
        var g = new IntEGraph();
        Id x = g.fresh(), y = g.fresh(), three = g.literal(3);
        Id a = op(g, Op.MUL, x, three), b = op(g, Op.MUL, y, three);
        System.setProperty("pku.polynomial", String.valueOf(!polynomial));
        var fork = g.new Fork();
        fork.graph.assumeEqual(fork.copy(a), fork.copy(b));
        check(IntEGraph.same(fork.copy(x), fork.copy(y)) == polynomial,
                "fork keeps polynomial=" + polynomial);
        check(!IntEGraph.same(x, y), "hypotheses stay local");
        g.assumeEqual(a, b);
        check(IntEGraph.same(x, y) == polynomial, "odd coefficient processing=" + polynomial);
    }

    private static void limited(String name, String value) {
        System.setProperty(name, value);
        var g = new IntEGraph();
        System.clearProperty(name);
        Id x = g.fresh(), y = g.fresh(), z = g.fresh();
        Id a = op(g, Op.ADD, x, op(g, Op.ADD, y, z));
        Id b = op(g, Op.ADD, z, op(g, Op.ADD, x, y));
        check(!IntEGraph.same(a, b), name + " stops expansion");
        check(IntEGraph.same(op(g, Op.SUB, a, a), g.literal(0)), "basic rules survive cutoff");
        g.assumeEqual(x, z);
        check(IntEGraph.same(a, b), "congruence closure survives cutoff");
    }

    public static void main(String[] args) {
        System.clearProperty("pku.polynomial");
        structural();
        modes(false);
        modes(true);
        limited("pku.saturation.nodes", "0");
        limited("pku.saturation.matches", "1");
    }
}
