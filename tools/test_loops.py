"""End-to-end safety checks for annotated Lab A programs. Run after tools/build.py."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SUITE = ROOT / "experiments/loops/a1"


class LoopTests(unittest.TestCase):
    def check_hint(self, program, annotation, status, expected=None, mode="verify", edits=(), *, overflow=False):
        source = SUITE / (program + ".java")
        with tempfile.TemporaryDirectory() as tmp:
            if edits:
                code = source.read_text(encoding="utf-8")
                for old, new in edits:
                    self.assertEqual(code.count(old), 1)
                    code = code.replace(old, new)
                variant = Path(tmp) / "a1" / source.name
                variant.parent.mkdir()
                variant.write_text(code, encoding="utf-8")
                if expected is not None:
                    answers = "".join(f"{k}: {v}\n" for k, v in expected.items())
                    variant.with_suffix(".out").write_text(answers, encoding="utf-8")
                else:
                    variant.with_suffix(".out").write_bytes(source.with_suffix(".out").read_bytes())
                source = variant
            hint = Path(tmp) / "candidate.inv"
            report = Path(tmp) / "report.json"
            hint.write_text(annotation, encoding="utf-8")
            cmd = [sys.executable, str(ROOT / "tools/compare.py"), "--polynomial", "on", "--loops", mode,
                   "--case", str(source), "--hints", str(hint), "--report", str(report)]
            if overflow:
                cmd.append("--overflow")
            run = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertTrue(report.exists(), run.stdout + run.stderr)
            data = json.loads(report.read_text(encoding="utf-8"))
            name = "a1-" + program
            result = data["after"][name]
            self.assertEqual(len(result["invariants"]), 1, run.stdout)
            message = result["invariants"][0]
            self.assertIn(message, run.stdout)
            self.assertEqual(message.split(" ", 2)[2].split(" | ")[0], status)
            # Some examples require the verified precision to score 2. A rejected
            # hint must restore the original answers, including its lower score.
            if expected is None:
                self.assertEqual(result["rows"], data["before"][name]["rows"])
            else:
                self.assertEqual(result["rows"], expected)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            return message

    def test_initiation(self):
        message = self.check_hint("Balance", "11: a + b == 1", "UNKNOWN initiation")
        self.assertIn("candidate [a + b == 1] | goal 0 == 1", message)

    def test_preservation(self):
        message = self.check_hint("Balance", "11: a - b == 0", "UNKNOWN preservation")
        self.assertIn("candidate [a - b == 0] | goal b@head + 1 == b@head - 1", message)
        self.assertIn("reduced [0 == 2]", message)

    def test_symbolic_obligation(self):
        message = self.check_hint("Balance", "11: a == b*b", "UNKNOWN preservation")
        self.assertIn("reduced [0 == 2*b@head]", message)

    def test_first_blocked_conjunct(self):
        message = self.check_hint("Offsets", "11: a == i-1\n11: b == i-1", "UNKNOWN preservation")
        self.assertIn("candidate [b == i-1]", message)
        self.assertIn("reduced [0 == -2]", message)

    def test_continue_edge(self):
        self.check_hint("ContinueBalance", "10: a == 2 * i", "UNKNOWN preservation")

    def test_missing_exit_value(self):
        message = self.check_hint("Balance", "11: i in {1,2}", "UNKNOWN preservation")
        self.assertIn("candidate [i in {1,2}] | goal 3 in [1, 2]", message)

    def test_no_circular_proof(self):
        self.check_hint("Balance", "11: a == b\n11: b == a", "UNKNOWN preservation")

    def test_product_equality(self):
        self.check_hint("HiddenSteps", "10: x*x == 4*y", "VERIFIED", {"1": "0"})

    def test_shared_factor(self):
        self.check_hint("SharedFactor", "12: x*y == a\n12: x*z == b", "VERIFIED", {"1": "0"})

    def test_shared_factor_reversed(self):
        self.check_hint("SharedFactor", "12: z*x == b\n12: y*x == a", "VERIFIED", {"1": "0"})

    def test_single_equation_is_not_enough(self):
        # A verified single premise must leave the goal as imprecise as the baseline.
        # The original .out intentionally demands the stronger two-premise answer.
        self.check_hint("SharedFactor", "12: x*y == a", "VERIFIED")

    def test_odd_coefficient(self):
        self.check_hint("OddFactor", "10: 3*x == 3*y", "VERIFIED", {"1": "0"})

    def test_scaling(self):
        self.check_hint("Scaling", "10: area*area*area == volume*volume", "VERIFIED", {"1": "0"})

    def test_scaling_reversed(self):
        self.check_hint("Scaling", "10: volume*volume == area*area*area", "VERIFIED", {"1": "0"})

    def test_missing_factor(self):
        # The update now produces n^4 on one side and n^6 on the other.
        self.check_hint("Scaling", "10: area*area*area == volume*volume", "UNKNOWN preservation",
                        edits=[("volume * n * n * n", "volume * n * n")])

    def test_no_variable_cancellation(self):
        # The common factor n is zero on exit, so area need not equal volume.
        # No iterations leave 1 - 1 = 0. One iteration gives 2 - 1 = 1.
        self.check_hint("Scaling", "10: area*n == volume*n", "VERIFIED", {"1": "+0"},
                        edits=[("area * n * n", "2"), ("volume * n * n * n", "1"),
                               ("n = n / 2", "n = 0"),
                               ("area * area * area - volume * volume", "area - volume")])

    def test_sum_of_squares(self):
        self.check_hint("Radius", "10: x*x + y*y == r*r", "VERIFIED", {"1": "0"})

    def test_reassignment_after_exit(self):
        # The equation relates the exit values only. After incrementing y the result is -4.
        self.check_hint("HiddenSteps", "10: x*x == 4*y", "VERIFIED", {"1": "-"},
                        edits=[("Benchmark.testSign(1,", "y++; Benchmark.testSign(1,")])

    def test_polynomial_difference(self):
        self.check_hint("HiddenSteps", "10: 0 == x*x - 4*y", "VERIFIED", {"1": "0"})

    def test_product_reversed(self):
        self.check_hint("HiddenSteps", "10: 4*y == x*x", "VERIFIED", {"1": "0"})

    def test_product_preservation(self):
        message = self.check_hint("HiddenSteps", "10: x*x == 3*y", "UNKNOWN preservation")
        self.assertIn("candidate [x*x == 3*y]", message)

    def test_product_wrong_initial_value(self):
        self.check_hint("HiddenSteps", "10: x*x == 4*y + 1", "UNKNOWN initiation")

    def test_same_left_side(self):
        self.check_hint("HiddenSteps", "10: x*x == 4*y\n10: x*x == y+y+y+y",
                        "VERIFIED", {"1": "0"})

    def test_reject_second_equation(self):
        message = self.check_hint("HiddenSteps", "10: x*x == 4*y\n10: x*x == 5*y",
                                  "UNKNOWN preservation")
        self.assertIn("candidate [x*x == 5*y]", message)

    def test_linear_products(self):
        self.check_hint("HiddenSteps", "10: 3*x == 2*y", "VERIFIED", {"1": "0"},
                        edits=[("y = y + x + 1", "y = y + 3"),
                               ("x * x - 4 * y", "3 * x - 2 * y")])

    def test_no_cancellation_by_two(self):
        # After one iteration 2*x is -2**32 over the integers, zero for a Java int.
        edits = [("y = y + x + 1;", "y = 0;"),
                 ("x = x + 2;", "x = -2147483648;"),
                 ("x * x - 4 * y", "x - y")]
        self.check_hint("HiddenSteps", "10: 2*x == 2*y", "UNKNOWN preservation", edits=edits)
        self.check_hint("HiddenSteps", "10: 2*x == 2*y", "VERIFIED", {"1": "-0"},
                        edits=edits, overflow=True)

    def test_product_break(self):
        self.check_hint("HiddenSteps", "10: x*x == 4*y", "VERIFIED", {"1": "+-0"},
                        edits=[("x = x + 2;", "if (n == 1) break; x = x + 2;")])

    def test_wrong_line(self):
        self.check_hint("Balance", "12: a + b == 0", "UNKNOWN no unique loop guard")

    def test_break_does_not_get_exit_fact(self):
        self.check_hint("BreakBalance", "10: a+b == 0", "VERIFIED", {"1": "+-0"})

    def test_joint_induction(self):
        self.check_hint("Offsets", "11: a == i-1\n11: b == 1-i", "VERIFIED", {"1": "0"})

    def test_opt_in_assume(self):
        self.check_hint("Balance", "11: a+b == 0", "ASSUMED", {"1": "0", "2": "+"}, "assume")


if __name__ == "__main__":
    unittest.main(verbosity=2)
