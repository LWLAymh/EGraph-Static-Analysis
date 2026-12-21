"""End-to-end checks for ghost variables and loop exit terms. Run after tools/build.py."""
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
                bounds="0 .. +-0", guard="i < n", post="", query="a - b", overflow=False):
        code = f"""package a1;
import benchmark.internal.Benchmark;
public class GhostProbe {{
    public static void main(String[] args) {{
        int n = args.length, i = 0;
        int {initial};
        {annotations}
        while ({guard}) {{
            {step}
        }}
        {post}
        Benchmark.testSign(1, {query});
    }}
}}
"""
        return self.run_probe(code, "a1", mode, bounds, overflow=overflow)

    def run_probe(self, code, profile, mode, bounds, *, overflow=False):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / profile / "GhostProbe.java"
            source.parent.mkdir()
            source.write_text(code, encoding="utf-8")
            source.with_suffix(".out").write_text(f"1: {bounds}\n", encoding="utf-8")
            report = Path(tmp) / "result.json"
            cmd = [sys.executable, str(ROOT / "tools/compare.py"), "--loops", mode,
                   "--case", str(source), "--report", str(report)]
            if overflow:
                cmd.append("--overflow")
            run = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            data = json.loads(report.read_text(encoding="utf-8"))
            before, after = (data[label][profile + "-GhostProbe"] for label in ("before", "after"))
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

    def test_snapshot_preserves_unchanged_term(self):
        messages, rows = self.analyze("""//@ ghost int saved = n
        //@ invariant n == saved""", initial="b = 2 * n", guard="i < 2", step="i++;",
            query="2 * n - b", bounds="0")
        self.assertIn("VERIFIED", messages[0])
        self.assertEqual(rows["1"], "0")

    def test_snapshot_preserves_restored_term(self):
        # n is written in the loop, but increment and decrement cancel even at MAX_VALUE.
        messages, rows = self.analyze("""//@ ghost int saved = n
        //@ invariant n == saved""", initial="b = 2 * n", guard="i < 2",
            step="n++; n--; i++;", query="2 * n - b", bounds="0")
        self.assertIn("VERIFIED", messages[0])
        self.assertEqual(rows["1"], "0")

    def reenter_main(self, mode, *, same_site=False, overlap=False, truncated=False):
        # Both calls execute the same loop and publish its exit value in a field.
        # Their results differ by one, so identifying their exit symbols is unsound.
        if same_site:
            calls = """int a = 0, b = 0;
            for (int k = 1; k <= 2; k++) {
                val = k;
                main(args);
                if (k == 1) a = out;
                else b = out;
            }"""
        elif overlap:
            # Both exit intervals overlap, so a check for conflicting numeric
            # constants alone cannot detect an accidental alias between exits.
            calls = """val = args.length % 3 + 1;
            main(args);
            int a = out;
            val++;
            main(args);
            int b = out;"""
        else:
            calls = """val = 1;
            main(args);
            int a = out;
            val = 2;
            main(args);
            int b = out;"""
        helpers = ""
        if truncated:
            # The two root sites differ, but both contexts end in the same
            # three calls. Keeping only these three sites must not equate a,b.
            calls = calls.replace("main(args)", "enter(args)")
            helpers = """static void enter(String[] a) { forward(a); }
    static void forward(String[] a) { bounce(a); }
    static void bounce(String[] a) { main(a); }"""
        if mode == "verify":
            setup = """//@ ghost int saved = n
        //@ invariant n == saved"""
            step = "i++;"
        else:
            setup = "int m = n;"
            step = "i++; n++; m++;"
        code = f"""package a5;
import benchmark.internal.Benchmark;
public class GhostProbe {{
    static int val, out;
    {helpers}
    public static void main(String[] args) {{
        if (val == 0) {{
            {calls}
            Benchmark.testSign(1, b - a);
            return;
        }}
        int n = val, i = 0;
        {setup}
        while (i < 2) {{
            {step}
        }}
        out = n;
    }}
}}
"""
        # One call context can merge both values. Its set must still contain +.
        bounds = "+ .. +-0" if same_site or truncated else "+"
        messages, rows = self.run_probe(code, "a5", mode, bounds)
        self.assertIn("+", rows["1"])
        return messages

    def test_snapshot_is_local_to_each_invocation(self):
        messages = self.reenter_main("verify")
        self.assertIn("VERIFIED", messages[0])

    def test_inferred_exit_is_local_to_each_invocation(self):
        messages = self.reenter_main("infer")
        self.assertTrue(any(message.endswith(("INFERRED n == m", "INFERRED m == n"))
                            for message in messages), messages)

    def test_exit_symbol_is_not_shared_on_repeated_call(self):
        messages = self.reenter_main("verify", same_site=True)
        self.assertIn("VERIFIED", messages[0])

    def test_exit_terms_with_overlapping_ranges(self):
        self.reenter_main("infer", overlap=True)

    def test_truncated_history_does_not_imply_equal_exits(self):
        self.reenter_main("verify", truncated=True)

    def test_snapshot_preserves_exact_value_across_overflow(self):
        # Use a symbolic cancellation so the Java compiler cannot fold x + 1.
        for overflow, sign in ((False, "+"), (True, "-")):
            with self.subTest(overflow=overflow):
                messages, rows = self.analyze("""//@ ghost int saved = x
        //@ invariant x == saved""", initial="x = n - n + 2147483647", guard="i < 2",
                    step="i++;", query="x + 1", bounds=sign, overflow=overflow)
                self.assertIn("VERIFIED", messages[0])
                self.assertEqual(rows["1"], sign)

    def test_exit_substitution_follows_ghost_alias(self):
        messages, rows = self.analyze("""//@ ghost int saved = n
        //@ invariant n == saved
        //@ invariant x == saved""", initial="b = 2 * n, x = n", guard="i < 2",
            step="x = x + 0; i++;", query="2 * x - b", bounds="0")
        self.assertIn("VERIFIED", messages[0])
        self.assertEqual(rows["1"], "0")

    def test_min_int_literal(self):
        messages, _ = self.analyze("""//@ ghost int low = -2147483648
        //@ invariant low == -2147483648""")
        self.assertIn("VERIFIED", messages[0])

    def test_invariant_cannot_mention_post_loop_local(self):
        messages, _ = self.analyze("""//@ ghost int g = 0
        //@ invariant g == 0
        //@ invariant future == future""", post="int future = n + 1;", query="future - future")
        self.assertIn("UNKNOWN not a loop entry variable future", messages[0])

    def test_inference_ignores_even_invalid_ghost_annotations(self):
        annotated = self.analyze(COLLISION, mode="infer")
        # Keep the source line numbers identical for a direct diagnostic comparison.
        plain = self.analyze("\n" * COLLISION.count("\n"), mode="infer")
        self.assertTrue(any("INFERRED" in message for message in plain[0]))
        self.assertEqual(annotated, plain)


if __name__ == "__main__":
    unittest.main(verbosity=2)
