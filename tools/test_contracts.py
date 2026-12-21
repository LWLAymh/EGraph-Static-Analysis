"""End-to-end checks for contract proofs and conservative fallback. Build the JAR first."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SUITE = ROOT / "experiments/contracts/a2"


class ContractTests(unittest.TestCase):
    def analyze(self, name, replace=(), profile="a2", fallback=None, infer=False, *, overflow=False):
        source = SUITE / (name + ".java")
        with tempfile.TemporaryDirectory() as tmp:
            case = Path(tmp) / profile / source.name
            case.parent.mkdir()
            text = source.read_text(encoding="utf-8")
            for old, new in replace:
                self.assertEqual(text.count(old), 1, old)
                text = text.replace(old, new)
            case.write_text(text, encoding="utf-8")
            case.with_suffix(".out").write_bytes(source.with_suffix(".out").read_bytes())
            report = Path(tmp) / "result.json"
            cmd = [sys.executable, str(ROOT / "tools/compare.py"), "--polynomial", "on", "--case", str(case),
                   "--infer-contracts" if infer else "--contracts", "--report", str(report)]
            if overflow:
                cmd.append("--overflow")
            run = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertTrue(report.exists(), run.stdout + run.stderr)
            data = json.loads(report.read_text(encoding="utf-8"))
            key = profile + "-" + name
            after = data["after"][key]
            messages = "\n".join(after["contracts"] + after["skipped"])
            # Mutants use the original .out only to run the harness. For rejected
            # specs compare every query with the unannotated analysis instead.
            if fallback is None:
                fallback = bool(replace) and profile == "a2"
            if fallback:
                self.assertEqual(after["rows"], data["before"][key]["rows"], messages)
            else:
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            return messages, after["rows"]

    def test_joint_preconditions(self):
        msg, rows = self.analyze("Guarded", [
            ("x == y", "x*y == a\n    //@ requires x*z == b"),
            ("result == 2 * x", "result == 0"),
            ("twice(int x, int y)", "cross(int x, int y, int z, int a, int b)"),
            ("if (x != y) return 42;\n        x = x + x;\n        return x;", "return a*z - b*y;"),
            ("twice(n, n + 0) - 2 * n", "cross(n, 2, 3, n+n, 3*n)"),
            ("twice(-1, 0)", "cross(0, 1, 1, 1, 0)")
        ], fallback=False)
        self.assertIn("cross VERIFIED", msg)
        self.assertIn("cross SKIPPED", msg)
        self.assertEqual(rows, {"1": "0", "2": "+"})

    def test_recursion(self):
        msg, rows = self.analyze("DoubleRec")
        self.assertIn("twice VERIFIED", msg)
        self.assertEqual(rows, {"1": "0"})

    def test_mutual(self):
        msg, rows = self.analyze("MutualRec")
        self.assertEqual(msg.count("VERIFIED"), 2)
        self.assertEqual(rows, {"1": "+", "2": "0"})

    def test_mutated_parameter(self):
        msg, rows = self.analyze("Accumulator")
        self.assertIn("add VERIFIED", msg)
        self.assertEqual(rows, {"1": "0"})

    def test_outside_precondition(self):
        msg, rows = self.analyze("Guarded")
        self.assertIn("twice VERIFIED", msg)
        self.assertIn("twice SKIPPED", msg)
        self.assertIn("goal -1 == 0", msg)
        self.assertEqual(rows["2"], "+")  # twice(-1, 0) returns 42, never -2

    def test_wrong_step(self):
        msg, _ = self.analyze("DoubleRec", [("2 * n", "3 * n")])
        self.assertIn("twice UNKNOWN return", msg)
        self.assertIn("goal", msg)
        self.assertIn("reduced", msg)

    def test_wrong_base_invalidates_cycle(self):
        msg, _ = self.analyze("MutualRec", [("return 1;", "return 2;")])
        self.assertIn("f UNKNOWN return", msg)
        self.assertIn("goal 2 == 1", msg)
        self.assertIn("g UNKNOWN dependency f", msg)

    def test_missing_recursive_precondition(self):
        msg, _ = self.analyze("Accumulator", [("acc = acc + 1", "acc = acc + 2")])
        self.assertIn("add UNKNOWN call add | require n + acc == 0", msg)
        self.assertIn("goal", msg)

    def test_unproved_call_is_a_fresh_local(self):
        # Each unproved invocation has its own value. Reading a value twice
        # preserves identity. An unrelated failed call must not mask the goal.
        extra = """    //@ ensures result == 3
    static int parent(int x, int y) {
        int z = twice(x, y);
        return z - z + 3;
    }
    //@ ensures result == 0
    static int separate(int x, int y) {
        return twice(x, y) - twice(y, x + 1);
    }
    //@ ensures result == 3
    static int wrong(int x, int y) {
        int z = twice(x, y);
        return z - z + 2;
    }
    //@ ensures result == 0
    static int direct(int x, int y) {
        int z = twice(x, y);
        if (x == 0) return z;
        return 0;
    }

"""
        main = "    public static void main"
        msg, _ = self.analyze("Guarded", [(main, extra + main)], fallback=False)
        self.assertIn("parent VERIFIED", msg)
        self.assertIn("separate UNKNOWN return", msg)
        self.assertIn("wrong UNKNOWN return", msg)
        self.assertIn("goal 2 == 3", msg)
        self.assertIn("direct UNKNOWN call twice | requires x == y", msg)

    def test_unused_contract_is_not_a_dependency(self):
        extra = """    //@ ensures result == 3
    static int parent(int x, int y) {
        int z = twice(x, y);
        return z - z + 3;
    }

"""
        main = "    public static void main"
        msg, _ = self.analyze("Guarded", [
            ("result == 2 * x", "result == 3 * x"), (main, extra + main)
        ])
        self.assertIn("twice UNKNOWN return", msg)
        self.assertIn("parent VERIFIED", msg)

    def test_infer_without_usable_callee_summary_or_recursive_base(self):
        extra = """    static int parent(int x, int y) {
        int z = twice(x, y);
        return z - z + 3;
    }
    static int spin(int x) {
        spin(x);
        return 0;
    }
    static int withBase(int x) {
        if (x == 0) return 0;
        withBase(x - 1);
        return 0;
    }

"""
        main = "    public static void main"
        msg, _ = self.analyze("Guarded", [(main, extra + main)], fallback=False, infer=True)
        self.assertIn("twice INFERRED requires x == y", msg)
        self.assertIn("parent INFERRED result == 3", msg)
        self.assertIn("spin UNKNOWN", msg)
        self.assertIn("withBase INFERRED result == 0", msg)

    def test_constant_difference_and_partial_correctness(self):
        # The difference is constant even when addition wraps. Ordering may
        # change at MAX_VALUE. Handwritten contracts only describe normal returns.
        extra = """    //@ ensures result == 0
    static int delta(int x) {
        if (x == x + 1) return 1;
        return 0;
    }
    //@ ensures result == 1
    static int order(int x) {
        if (x + 1 > x) return 1;
        return 0;
    }
    //@ ensures result == 0
    static int spin(int x) {
        spin(x);
        return 0;
    }

"""
        main = "    public static void main"
        msg, _ = self.analyze("Guarded", [(main, extra + main)], fallback=False, overflow=True)
        self.assertIn("delta VERIFIED", msg)
        self.assertIn("order UNKNOWN", msg)
        self.assertIn("spin VERIFIED", msg)

    def test_shifted_equality(self):
        msg, rows = self.analyze("Guarded", [
            ("x == y", "x + 2 == 0"), ("2 * x", "-4"),
            ("if (x != y)", "if (x != -2)"),
            ("twice(n, n + 0) - 2 * n", "twice(-2, n) + 4")
        ], fallback=False)
        self.assertIn("twice VERIFIED", msg)
        self.assertIn("goal 1 == 0", msg)
        self.assertEqual(rows, {"1": "0", "2": "+"})

    def test_two_equalities(self):
        msg, _ = self.analyze("Guarded", [
            ("x == y", "x == y\n    //@ requires y + 2 == 0"),
            ("2 * x", "-4"), ("twice(n, n + 0) - 2 * n", "twice(-2, -2) + 4")
        ], fallback=False)
        self.assertIn("twice VERIFIED", msg)

    def test_reject_inequalities(self):
        for op in ("!=", ">", "<", ">=", "<="):
            with self.subTest(op=op):
                msg, _ = self.analyze("Guarded", [("x == y", "x " + op + " 0")])
                self.assertIn("UNKNOWN requires expects an equality", msg)

    def test_cancellation_by_two_depends_on_overflow(self):
        # Without wraparound the two arguments must agree. With wraparound,
        # x = MIN_VALUE and y = 0 meet the premise but trigger the return of 42.
        premise = [("x == y", "2 * x == 2 * y")]
        msg, _ = self.analyze("Guarded", premise, fallback=False)
        self.assertIn("twice VERIFIED", msg)
        msg, _ = self.analyze("Guarded", premise, overflow=True)
        self.assertIn("twice UNKNOWN return", msg)

    def test_equality_is_path_local(self):
        msg, _ = self.analyze("DoubleRec", [("return twice(n - 1) + 2;", "return 0;")])
        self.assertIn("twice UNKNOWN return", msg)

    def test_unrecognized_parameter(self):
        msg, _ = self.analyze("DoubleRec", [("2 * n", "2 * unknown")])
        self.assertIn("UNKNOWN unknown parameter", msg)

    def test_heap_effect(self):
        msg, rows = self.analyze("Guarded", [
            ("    //@ requires", "    static int saved;\n    //@ requires"),
            ("        x = x + x;", "        saved = 42;\n        x = x + x;"),
            ("Benchmark.testSign(2, twice(-1, 0));", "Benchmark.testSign(2, saved);")
        ], profile="a5")
        self.assertIn("twice VERIFIED", msg)
        self.assertEqual(rows["2"], "+")


if __name__ == "__main__":
    unittest.main()
