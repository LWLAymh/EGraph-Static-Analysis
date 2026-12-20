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
    def check_hint(self, program, annotation, status, expected=None, mode="verify"):
        source = SUITE / (program + ".java")
        with tempfile.TemporaryDirectory() as tmp:
            hint = Path(tmp) / "candidate.inv"
            report = Path(tmp) / "report.json"
            hint.write_text(annotation, encoding="utf-8")
            cmd = [sys.executable, str(ROOT / "tools/compare.py"), "--loops", mode,
                   "--case", str(source), "--hints", str(hint), "--report", str(report)]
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
        self.check_hint("Balance", "11: a == b\n11: b == a", "UNKNOWN cyclic definitions")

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
