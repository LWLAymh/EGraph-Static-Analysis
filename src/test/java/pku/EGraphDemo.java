package pku;

import static pku.IntEGraph.Op.ADD;
import static pku.IntEGraph.Op.DIV;
import static pku.IntEGraph.Op.MUL;
import static pku.IntEGraph.Op.REM;
import static pku.IntEGraph.Op.SUB;

/** JDK-only checks of expression equality, independent of the Tai-e frontend. */
public final class EGraphDemo {
    private final IntEGraph graph = new IntEGraph();

    private IntEGraph.Id op(IntEGraph.Op op, IntEGraph.Id a, IntEGraph.Id b) {
        var result = graph.apply(op, a, b, false);
        if (result == null) throw new AssertionError("Unexpected node budget exhaustion");
        return result;
    }

    private void equal(String description, IntEGraph.Id left, IntEGraph.Id right) {
        var difference = op(SUB, left, right);
        if (!IntEGraph.same(left, right) || !Integer.valueOf(0).equals(difference.constant())) {
            throw new AssertionError(description);
        }
        System.out.println("PASS  " + description);
    }

    private void run() {
        var a = op(SUB, graph.inputLength, graph.literal(4));
        var three = graph.literal(3);
        var b = op(DIV, a, three);
        var c = op(REM, a, graph.literal(5));

        equal("a - a = 0", op(SUB, a, a), graph.literal(0));
        equal("a + b = b + a", op(ADD, a, b), op(ADD, b, a));
        equal("a * (b + c) = a*b + a*c",
                op(MUL, a, op(ADD, b, c)), op(ADD, op(MUL, a, b), op(MUL, a, c)));
        equal("3*a + 2*a = 5*a",
                op(ADD, op(MUL, three, a), op(MUL, graph.literal(2), a)),
                op(MUL, graph.literal(5), a));
        equal("(a / 3)*3 + a % 3 = a", op(ADD, op(MUL, b, three), op(REM, a, three)), a);

        // The tempting division rewrite fails for a = 2, since Java truncates toward zero.
        if (IntEGraph.same(op(DIV, op(ADD, a, a), three), op(ADD, b, b))) {
            throw new AssertionError("Unsound division rewrite");
        }
        System.out.println("PASS  (a+a)/3 and a/3+a/3 remain distinct");
    }

    public static void main(String[] args) {
        new EGraphDemo().run();
    }
}
