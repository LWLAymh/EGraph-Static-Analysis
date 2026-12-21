"""Integer arithmetic and control-flow regression probes. Run after tools/build.py."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class SemanticsTests(unittest.TestCase):
    def check_program(self, body, answers, *, members="", helper="", contracts=False, overflow=False):
        """Check both engines against exact signs or the course's 'lower .. upper' bounds."""
        code = f"""package a5;
import benchmark.internal.Benchmark;
public class Probe {{
    {members}
    public static void main(String[] args) {{
        int n = args.length;
        {body}
    }}
}}
{helper}
"""
        expected = {str(i): sign for i, sign in enumerate(answers, 1)}
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "a5" / "Probe.java"
            source.parent.mkdir()
            source.write_text(code, encoding="utf-8")
            source.with_suffix(".out").write_text(
                "".join(f"{key}: {sign}\n" for key, sign in expected.items()), encoding="utf-8")
            report = Path(tmp) / "results.json"
            command = [sys.executable, str(ROOT / "tools/compare.py"), "--polynomial", "compare",
                       "--case", str(source), "--report", str(report)]
            if contracts:
                command.append("--contracts")
            if overflow:
                command.append("--overflow")
            run = subprocess.run(command, capture_output=True, text=True, timeout=150)
            self.assertTrue(report.exists(), run.stdout + run.stderr)
            data = json.loads(report.read_text(encoding="utf-8"))
            self.assertIs(data["metadata"]["overflow"], overflow)
            for label in ("before", "after"):
                with self.subTest(engine=label):
                    result = data[label]["a5-Probe"]
                    self.assertEqual(result["score"], 2,
                                     f"Expected {expected}, got {result['rows']}\n{run.stdout}")
                    if contracts:
                        self.assertIn("guarded VERIFIED", "\n".join(result["contracts"]))
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    # Use parameters so javac cannot fold MIN_VALUE operations before analysis.
    ARITHMETIC_MEMBERS = """
    static int negate(int x) { return -x; }
    static int divide(int x) { return x / -1; }"""
    ARITHMETIC_BODY = """
        int x = n + 2147483647;
        int restored = x - 2147483647;
        int flag = 1;
        if (x < 0) flag = -1;
        Benchmark.testSign(1, x);
        Benchmark.testSign(2, flag);
        Benchmark.testSign(3, n * n);
        int y = n == 0 ? -2147483648 : -1;
        Benchmark.testSign(4, -y);
        Benchmark.testSign(5, y / -1);
        Benchmark.testSign(6, negate(-2147483648));
        Benchmark.testSign(7, divide(-2147483648));
        Benchmark.testSign(8, restored);
        int mixed = n - 4;
        Benchmark.testSign(9, mixed * mixed);
        int wide = divide(-2147483648);
        Benchmark.testSign(10, wide > 2147483647 ? 1 : -1);"""

    def test_default_mathematical_integers(self):
        # x stays positive, and negating or dividing MIN_VALUE gives 2147483648.
        self.check_program(self.ARITHMETIC_BODY, ["+", "+", "+0", "+", "+", "+", "+", "+0", "+0", "+"],
                           members=self.ARITHMETIC_MEMBERS)

    def test_wraparound_and_reachability(self):
        # n=0 and n=1 give opposite signs. 46341 squared wraps to a negative int.
        # Subtracting MAX_VALUE still recovers n in both arithmetic modes.
        self.check_program(self.ARITHMETIC_BODY,
                           ["+-0", "+-0", "+-0", "+-0", "+-0", "-", "-", "+0", "+-0", "-"],
                           members=self.ARITHMETIC_MEMBERS, overflow=True)

    def test_bounded_arithmetic_remains_precise(self):
        self.check_program("""
        if (n > 32) n = 32;
        int x = n * n;
        Benchmark.testSign(1, x);
        Benchmark.testSign(2, x + 1);
        Benchmark.testSign(3, -x);""", ["+0", "+", "-0"], overflow=True)

    def test_backedges_survive_visit_budget(self):
        # The first guard has two small operands, but j reaches 6 only on
        # iteration 11, after the eight separately tracked visits. n=0 exits early.
        self.check_program("""
        int flag = 1;
        for (int i = 0; i < 2; ++i) {
            int j = -5;
            while (j < 7) {
                ++j;
                if (j == 6) flag = -1;
                if (n == 0) break;
            }
        }
        Benchmark.testSign(1, flag);""", ["+-0"])

    def test_nested_loops_reach_both_int_limits_without_wrap(self):
        # Exactly twelve updates reach MAX_VALUE and MIN_VALUE. A spurious
        # thirteenth update would flip both signs.
        self.check_program("""
        int x = 2147483635, y = -2147483636;
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 4; ++j) {
                ++x;
                --y;
            }
        }
        Benchmark.testSign(1, x);
        Benchmark.testSign(2, y);""", ["+", "-"], overflow=True)

    def test_narrowing_casts_and_guarded_call(self):
        # Keep casts inside methods to avoid javac folding the literal inputs.
        # (byte)255 is -1, so guarded's equality precondition fails.
        self.check_program("""
        Benchmark.testSign(1, asByte(255));
        Benchmark.testSign(2, asShort(65535));
        Benchmark.testSign(3, asChar(-1));
        Benchmark.testSign(4, check(255));""", ["-", "-", "+", "-"], contracts=True, members="""
    static int asByte(int x) { return (byte) x; }
    static int asShort(int x) { return (short) x; }
    static int asChar(int x) { return (char) x; }
    //@ requires x == y
    //@ ensures result == 2 * x
    static int guarded(int x, int y) { if (x != y) return -1; return x + x; }
    static int check(int x) { return guarded((byte) x, x); }""")

    def test_class_initializers(self):
        self.check_program("""
        Benchmark.testSign(1, v);
        Benchmark.testSign(2, Holder.w);""", ["-", "+"],
                           members="static int v = -3;",
                           helper="class Holder { static int w; static { w = 11; } }")

    def test_inherited_static_call_initializes_only_the_declaring_class(self):
        # Parent.f is referenced via Child, but only Child.touch starts Child's initializer.
        self.check_program("""
        Child.f();
        Benchmark.testSign(1, Parent.x);
        Child.touch();
        Benchmark.testSign(2, Parent.x);""", ["+", "-"], helper="""
class Parent {
    static int x = 1;
    static void f() {}
}
class Child extends Parent {
    static { x = -1; }
    static void touch() {}
}""")

    def test_subclass_in_progress_during_parent_initialization(self):
        # The first use of Child starts initialization of Parent. Its read of
        # Child.y sees the default 0, and Child.y is assigned only afterwards.
        self.check_program("""
        Benchmark.testSign(1, Child.y);
        Benchmark.testSign(2, Parent.x);
        Benchmark.testSign(3, Other.y);
        Benchmark.testSign(4, Base.x);""", ["+", "-", "+", "-"], helper="""
class Parent { static int x = Child.y == 0 ? -1 : 1; }
class Child extends Parent { static int y = 3; }
class Base { static int x = Other.y == 0 ? -1 : 1; }
class Other extends Base { static int y = -Base.x; }""")

    def test_instanceof_and_interface_default_method(self):
        self.check_program("""
        Object value = new Item();
        int v = 1;
        if (value instanceof Item) v = -1;
        Benchmark.testSign(1, v);
        Flag flag = (Flag) value;
        Benchmark.testSign(2, flag.go());
        Object o = "test";
        int sign = 1;
        if (o instanceof String) sign = -1;
        Benchmark.testSign(3, sign);""", ["-", "-", "-"], helper="""
interface Flag { default int go() { return -1; } }
class Item implements Flag {}""")

    def test_most_specific_default_and_interface_initialization(self):
        # The redundant parent in Item's interface list must not win dispatch.
        # Constructing Runner also initializes Action because it declares a default.
        self.check_program("""
        Flag x = new Item();
        Benchmark.testSign(1, x.go());
        Benchmark.testSign(2, k);
        new Runner();
        Benchmark.testSign(3, k);""", ["-", "+", "-"], members="""
    static int k = 1;
    static int mark() { k = -1; return -1; }""", helper="""
interface Flag { default int go() { return 1; } }
interface Specific extends Flag { default int go() { return -1; } }
class Item implements Flag, Specific {}
interface Action {
    int number = Probe.mark();
    default int apply() { return 1; }
}
class Runner implements Action {}""")

    def test_entry_array_and_element_reachability(self):
        # No arguments give positive values. One non-null argument gives negatives.
        self.check_program("""
        int arrayFlag = 1, elementFlag = 1;
        if (n > 0 && args != null) arrayFlag = -1;
        if (n > 0 && args[0] != null) elementFlag = -1;
        Benchmark.testSign(1, arrayFlag);
        Benchmark.testSign(2, elementFlag);""", ["+-0", "+-0"])

    def test_arrays_fill_and_empty_ranges(self):
        # Fill through an alias. A possibly empty final range must keep the old value.
        self.check_program("""
        int[] xs = {1, 1};
        int[] alias = xs;
        java.util.Arrays.fill(alias, -1);
        Benchmark.testSign(1, xs[0]);
        java.util.Arrays.fill(alias, 0, 0, 2);
        Benchmark.testSign(2, xs[0]);
        java.util.Arrays.fill(alias, 1, 2, 3);
        Benchmark.testSign(3, xs[0]);
        Benchmark.testSign(4, xs[1]);
        int end = n == 0 ? 0 : 1;
        java.util.Arrays.fill(alias, 0, end, 4);
        Benchmark.testSign(5, xs[0]);""", ["-", "-", "-", "+", "+-0"])

    def test_partial_fill_and_array_sort(self):
        # A full fill overwrites every positive index, but a partial fill may not
        # overwrite their shared cell. A precise index domain can also pass.
        self.check_program("""
        int[] xs = {1, 1, 1};
        java.util.Arrays.fill(xs, -1);
        Benchmark.testSign(1, xs[2]);
        java.util.Arrays.fill(xs, 1, 2, 3);
        Benchmark.testSign(2, xs[1]);
        Benchmark.testSign(3, xs[2]);
        int[] ys = {1, -2};
        java.util.Arrays.sort(ys);
        Benchmark.testSign(4, ys[0]);""", ["-", "+ .. +-0", "- .. +-0", "- .. +-0"])

    def test_switch_targets(self):
        # The no-switch path is positive. Both other signs require a case target.
        self.check_program("""
        int r = 1;
        if (n > 0) {
            switch (n) {
                case 1: r = -1; break;
                case 100: r = 0; break;
                default: r = 3;
            }
        }
        Benchmark.testSign(1, r);
        Benchmark.testSign(2, pick(1));
        Benchmark.testSign(3, pick(42));""", ["+-0", "-", "+"], members="""
    static int pick(int x) {
        switch (x) {
            case 0: return 0;
            case 1: return -1;
            case 2: return 0;
            default: return 1;
        }
    }""")

    def test_library_return_is_not_bottom(self):
        # Both branches reach the join even without a summary for Math.abs.
        self.check_program("""
        int x;
        if (n == 0) x = Math.abs(-2);
        else x = -1;
        Benchmark.testSign(1, x);
        Benchmark.testSign(2, -x);""", ["+-0", "+-0"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
