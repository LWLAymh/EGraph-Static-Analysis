"""End-to-end checks for independent E-graph inference. Run after tools/build.py."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class InferenceTests(unittest.TestCase):
    def analyze(self, body, bounds, method=""):
        profile = "a2" if method else "a1"
        flags = ["--infer-contracts"] if method else ["--loops", "infer"]
        code = f"""package {profile};
import benchmark.internal.Benchmark;
public class Probe {{
    {method}
    public static void main(String[] args) {{
        int n = args.length;
        {body}
    }}
}}
"""
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / profile / "Probe.java"
            source.parent.mkdir()
            source.write_text(code, encoding="utf-8")
            source.with_suffix(".out").write_text(f"1: {bounds}\n", encoding="utf-8")
            report = Path(tmp) / "result.json"
            cmd = [sys.executable, str(ROOT / "tools/compare.py"), *flags,
                   "--case", str(source), "--report", str(report)]
            run = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            data = json.loads(report.read_text(encoding="utf-8"))
            key = profile + "-Probe"
            before, after = data["before"][key], data["after"][key]
            self.assertTrue(before["egraph"] and after["egraph"])
            self.assertFalse(before["polynomial"] or after["polynomial"])
            messages = after["contracts" if method else "invariants"]
            return before["rows"]["1"], after["rows"]["1"], messages

    def test_balance_without_hints(self):
        # A misplaced annotation would make the manual annotation parser fail.
        before, after, messages = self.analyze("""
        //@ invariant a + b == 42
        int a = 0, b = 0;
        for (int i = 1; i <= n; ++i) {
            a++;
            b--;
        }
        Benchmark.testSign(1, a + b);""", "0")
        self.assertTrue(any("INFERRED a + b == 0" in line for line in messages))
        self.assertEqual(after, "0")
        self.assertNotEqual(before, after)

    def test_swapped_constants_need_joint_induction(self):
        # Both are zero on concrete executions. Each isolated hypothesis fails
        # when the other variable has an arbitrary value at the loop head.
        _, _, messages = self.analyze("""
        int a = 0, b = 0;
        while (n > 0) {
            int temp = a;
            a = b;
            b = temp;
            n--;
        }
        Benchmark.testSign(1, a);""", "0 .. +-0")
        self.assertTrue(any("INFERRED" in line for line in messages))
        for message in messages:
            equation = message.partition("INFERRED")[2].translate(str.maketrans("", "", " ()"))
            self.assertNotIn(equation, {"a==0", "b==0", "0==a", "0==b"}, message)

    def test_continue_breaks_balance(self):
        # Zero iterations give 0. Every positive trip count gives 1.
        self.analyze("""
        int i = 0, a = 0, b = 0;
        while (i < n) {
            i++;
            a++;
            if (i == 1) continue;
            b--;
        }
        Benchmark.testSign(1, a + b);""", "+0 .. +-0")

    def test_recursive_summary(self):
        before, after, messages = self.analyze(
            "Benchmark.testSign(1, twice(n) - (n + n));", "0", """
        //@ ensures result == 42
        static int twice(int x) {
            if (x == 0) return 0;
            return twice(x - 1) + 2;
        }""")
        self.assertIn("INFERRED", "\n".join(messages))
        self.assertNotEqual(before, after)

    def test_mutual_recursion_needs_a_base(self):
        # The call result is ignored but control cannot continue until the
        # callee returns. Only the second pair has a finite path to a return.
        _, _, messages = self.analyze("Benchmark.testSign(1, 3);", "+", """
        static int spinA(int x) { spinB(x); return 0; }
        static int spinB(int x) { spinA(x); return 1; }
        static int finiteA(int x) { finiteB(x); return 0; }
        static int finiteB(int x) {
            if (x == 0) return 1;
            finiteA(x - 1);
            return 1;
        }""")
        text = "\n".join(messages)
        self.assertIn("spinA UNKNOWN", text)
        self.assertIn("spinB UNKNOWN", text)
        self.assertIn("finiteA INFERRED result == 0", text)
        self.assertIn("finiteB INFERRED result == 1", text)

    def test_nonzero_difference_excludes_equality(self):
        _, _, messages = self.analyze("Benchmark.testSign(1, delta(n));", "0", """
        static int delta(int x) {
            if (x + 1 == x) return 1;
            if (x != x + 1) return 0;
            return 2;
        }""")
        self.assertIn("delta INFERRED result == 0", "\n".join(messages))

    def test_guarded_summary_checks_arguments(self):
        _, after, messages = self.analyze(
            "Benchmark.testSign(1, f(-1, 0));", "+", """
        static int f(int x, int y) {
            if (x != y) return 42;
            return x + x;
        }""")
        self.assertEqual(after, "+")
        self.assertIn("INFERRED requires", "\n".join(messages))

    def test_composite_summary_uses_original_arguments(self):
        _, _, messages = self.analyze(
            "Benchmark.testSign(1, f(n, n) - ((n + 7) * n));", "0", """
        static int f(int x, int y) {
            x += 7;
            return x * y;
        }""")
        self.assertIn("result == (x + 7) * y", "\n".join(messages))

    def test_all_normal_returns_matter(self):
        # At n == 0 the difference is 7. For n > 0 it is zero.
        _, _, messages = self.analyze("Benchmark.testSign(1, f(n) - (n + n));", "+0 .. +-0", """
        //@ ensures result == 2 * x
        static int f(int x) {
            if (x == 0) return 7;
            return x + x;
        }""")
        self.assertIn("UNKNOWN", "\n".join(messages))


if __name__ == "__main__":
    unittest.main(verbosity=2)
