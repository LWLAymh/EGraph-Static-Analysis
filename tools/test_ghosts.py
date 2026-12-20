"""End-to-end checks for handwritten ghost variables. Run after tools/build.py."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
STEP = "a++; b++; i++;"
COLLISION = """//@ ghost int a = 0
        //@ update a = a + 1
        //@ invariant a == b"""


class GhostTests(unittest.TestCase):
    def analyze(self, annotations, *, mode="verify", initial="a = 0, b = 0", step=STEP,
                bounds="0 .. +-0"):
        code = f"""package a1;
import benchmark.internal.Benchmark;
public class GhostProbe {{
    public static void main(String[] args) {{
        int n = args.length, i = 0;
        int {initial};
        {annotations}
        while (i < n) {{
            {step}
        }}
        Benchmark.testSign(1, a - b);
    }}
}}
"""
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "a1" / "GhostProbe.java"
            source.parent.mkdir()
            source.write_text(code, encoding="utf-8")
            source.with_suffix(".out").write_text(f"1: {bounds}\n", encoding="utf-8")
            report = Path(tmp) / "result.json"
            cmd = [sys.executable, str(ROOT / "tools/compare.py"), "--loops", mode,
                   "--case", str(source), "--report", str(report)]
            run = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            data = json.loads(report.read_text(encoding="utf-8"))
            before, after = (data[label]["a1-GhostProbe"] for label in ("before", "after"))
            messages = after["invariants"]
            if mode in ("verify", "assume"):
                self.assertEqual(len(messages), 1, run.stdout)
                if "UNKNOWN" in messages[0]:
                    self.assertEqual(after["rows"], before["rows"])
            return messages, after["rows"]

    def test_initial_snapshot_and_backedge_reads(self):
        # The snapshot is immutable. The update must see the incremented a on both edges.
        messages, rows = self.analyze("""//@ ghost int start = n
        //@ ghost int current = n
        //@ update current = a
        //@ invariant n == start
        //@ invariant a == current
        //@ invariant b == current""", initial="a = n, b = n", bounds="0",
            step="a++; b++; i++; if (i == 1) continue; a++; b++;")
        self.assertIn("VERIFIED", messages[0])
        self.assertEqual(rows, {"1": "0"})

    def test_parallel_swap_uses_old_ghost_values(self):
        messages, _ = self.analyze("""//@ ghost int x = 0
        //@ ghost int y = 1
        //@ update x = y
        //@ update y = x
        //@ invariant a == x
        //@ invariant b == y""", initial="a = 0, b = 1", bounds="+-0",
            step="int tmp = a; a = b; b = tmp; i++;")
        self.assertIn("VERIFIED", messages[0])

    def test_wrong_initializer(self):
        messages, _ = self.analyze("""//@ ghost int g = 1
        //@ update g = g + 1
        //@ invariant a == g
        //@ invariant b == g""")
        self.assertIn("UNKNOWN initiation", messages[0])

    def test_update_fails_only_on_continue(self):
        messages, _ = self.analyze("""//@ ghost int g = 0
        //@ update g = g + 1
        //@ invariant a == g
        //@ invariant b == g""", step="i++; if (i == 1) continue; a++; b++;")
        self.assertIn("UNKNOWN preservation", messages[0])

    def test_no_unchecked_ghost_in_assume_mode(self):
        messages, _ = self.analyze("""//@ ghost int g = 0
        //@ update g = g + 2
        //@ invariant a == g""", mode="assume")
        self.assertIn("UNKNOWN preservation", messages[0])

    def test_break_does_not_receive_ghost_equalities(self):
        messages, rows = self.analyze("""//@ ghost int k = 0
        //@ update k = k + 1
        //@ invariant a == k
        //@ invariant b == k""", step="a++; i++; if (i == 2) break; b++;", bounds="+0 .. +-0")
        self.assertIn("VERIFIED", messages[0])
        self.assertNotEqual(rows["1"], "0")

    def test_duplicate_updates_are_rejected(self):
        messages, _ = self.analyze("""//@ ghost int g = 0
        //@ update g = g + 1
        //@ update g = a
        //@ invariant a == g""")
        self.assertIn("duplicate update", messages[0])

    def test_real_local_cannot_be_shadowed(self):
        messages, _ = self.analyze(COLLISION)
        self.assertIn("UNKNOWN", messages[0])

    def test_undeclared_update_target(self):
        messages, _ = self.analyze("""//@ ghost int g = 0
        //@ update missing = g + 1
        //@ invariant a == b""")
        self.assertIn("UNKNOWN", messages[0])

    def test_inference_ignores_even_invalid_ghost_annotations(self):
        annotated = self.analyze(COLLISION, mode="infer")
        # Keep the source line numbers identical for a direct diagnostic comparison.
        plain = self.analyze("\n" * COLLISION.count("\n"), mode="infer")
        self.assertTrue(any("INFERRED" in message for message in plain[0]))
        self.assertEqual(annotated, plain)


if __name__ == "__main__":
    unittest.main(verbosity=2)
