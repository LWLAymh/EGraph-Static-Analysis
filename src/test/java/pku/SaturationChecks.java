package pku;

import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

import java.io.ByteArrayOutputStream;
import java.io.PrintStream;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;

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

    private static void unrelatedWork() {
        var g = new IntEGraph();
        // A full rescan per insert would use 447 * 448 / 2 > 100,000 matches
        // without once seeing an applicable expansion.
        for (int i = 0; i < 447; i++) op(g, Op.ADD, g.fresh(), g.fresh());
        Id x = g.fresh(), y = g.fresh(), z = g.fresh();
        Id a = op(g, Op.ADD, x, op(g, Op.ADD, y, z));
        Id b = op(g, Op.ADD, z, op(g, Op.ADD, x, y));
        check(IntEGraph.same(a, b), "unrelated inserts leave budget for associativity");
    }

    private static void lateMerges() {
        var g = new IntEGraph();
        Id x = g.fresh(), y = g.fresh(), u = g.fresh(), v = g.fresh();
        Id sum = op(g, Op.ADD, x, y);
        Id twice = op(g, Op.MUL, g.literal(2), x);
        Id lhs = op(g, Op.ADD, op(g, Op.MUL, x, u), op(g, Op.MUL, y, v));
        g.assumeEqual(op(g, Op.ADD, u, v), g.literal(6));
        Id rhs = op(g, Op.MUL, g.literal(6), x);
        var fork = g.new Fork();
        fork.graph.assumeEqual(fork.copy(x), fork.copy(y));
        check(IntEGraph.same(fork.copy(sum), fork.copy(twice)), "a merge wakes existing parents");
        check(IntEGraph.same(fork.copy(lhs), fork.copy(rhs)),
                "a merge wakes grandparents to factor x*u + y*v");
        check(!IntEGraph.same(lhs, rhs) && !IntEGraph.same(sum, twice), "fork schedules stay local");
        g.assumeEqual(x, y);
        check(IntEGraph.same(lhs, rhs), "the parent graph retains its reverse index");
    }

    private static void deferredRound() {
        System.setProperty("pku.saturation.rounds", "1");
        var g = new IntEGraph();
        System.clearProperty("pku.saturation.rounds");
        Id x = g.fresh(), one = g.literal(1);
        Id rhs = op(g, Op.SUB, op(g, Op.MUL, x, x), one);
        Id lhs = op(g, Op.MUL, op(g, Op.ADD, x, one), op(g, Op.SUB, x, one));
        check(!IntEGraph.same(lhs, rhs), "distribution needs more than one round");
        var fork = g.new Fork();
        var child = fork.graph;
        for (int i = 0; i < 8; i++) op(child, Op.ADD, child.fresh(), child.fresh());
        check(IntEGraph.same(fork.copy(lhs), fork.copy(rhs)), "fork resumes deferred matches");
        check(!IntEGraph.same(lhs, rhs), "child work does not consume pending parent matches");
        for (int i = 0; i < 8; i++) op(g, Op.ADD, g.fresh(), g.fresh());
        check(IntEGraph.same(lhs, rhs), "parent resumes deferred matches");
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

    private static void fullGraph(boolean polynomial) {
        System.setProperty("pku.polynomial", String.valueOf(polynomial));
        var g = new IntEGraph();
        System.clearProperty("pku.polynomial");
        Id x = g.fresh(), y = g.fresh();
        Id sum = op(g, Op.ADD, x, y);
        for (int i = 1; i < 1024; i++) {
            if (op(g, Op.ADD, g.fresh(), g.fresh()) == null) throw new AssertionError("early cutoff");
        }
        var stdout = System.out;
        var buffer = new ByteArrayOutputStream();
        try (var log = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
            System.setOut(log);
            Id zero = g.literal(0);
            Id boundary = op(g, Op.ADD, g.literal(Integer.MAX_VALUE), g.literal(1));
            BigInteger expected = IntEGraph.OVERFLOW
                    ? BigInteger.valueOf(Integer.MIN_VALUE) : BigInteger.ONE.shiftLeft(31);
            if (!IntEGraph.same(op(g, Op.ADD, x, y), sum)
                    || !IntEGraph.same(op(g, Op.SUB, x, x), zero)
                    || !IntEGraph.same(g.apply(Op.SUB, null, null, true), zero)
                    || !IntEGraph.same(op(g, Op.SUB, sum, x), y)
                    || boundary == null || !expected.equals(boundary.exactConstant())) {
                throw new AssertionError("memoization and direct rewrites at graph limit");
            }
            if (op(g, Op.DIV, zero, zero) != null || op(g, Op.MUL, x, y) != null) {
                throw new AssertionError("unsupported terms at graph limit must remain unknown");
            }
            var fork = g.new Fork();
            Id v = fork.copy(x);
            if (!IntEGraph.same(op(fork.graph, Op.SUB, v, v), fork.copy(zero))) {
                throw new AssertionError("fork lost direct rewrites");
            }
        } finally {
            System.setOut(stdout);
        }
        check(buffer.toString(StandardCharsets.UTF_8).strip().equals("GRAPH_LIMIT nodes entries=1024"),
                "full graph keeps direct rewrites and reports once, polynomial=" + polynomial);
    }

    public static void main(String[] args) {
        System.clearProperty("pku.polynomial");
        structural();
        unrelatedWork();
        lateMerges();
        deferredRound();
        modes(false);
        modes(true);
        limited("pku.saturation.nodes", "0");
        limited("pku.saturation.matches", "1");
        fullGraph(false);
        fullGraph(true);
    }
}
