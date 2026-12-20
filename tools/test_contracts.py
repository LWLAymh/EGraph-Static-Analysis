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
    def analyze(self, name, replace=(), profile="a2", fallback=None):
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
            run = subprocess.run([sys.executable, str(ROOT / "tools/compare.py"), "--polynomial", "on", "--case", str(case),
                                  "--contracts", "--report", str(report)],
                                 capture_output=True, text=True, timeout=120)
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

    def test_no_cancellation_by_two(self):
        msg, _ = self.analyze("Guarded", [("x == y", "2 * x == 2 * y")])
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
