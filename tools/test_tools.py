"""Regression tests for the measurement harness. No JDK or course checkout required."""
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import build, compare
else:
    import build
    import compare


class ToolTests(unittest.TestCase):
    def test_inherited_analysis_flags_stop_comparison(self):
        for name, value in [
            ("_JAVA_OPTIONS", "-Xmx1g -Dpku.egraph=true"),
            ("JAVA_TOOL_OPTIONS", '"-Dpku.contracts=private file.spec"'),
            ("JDK_JAVA_OPTIONS", "-Dfile.encoding=UTF-8\t-Dpku.saturation.nodes=1"),
        ]:
            with self.subTest(name=name), patch.dict(os.environ, {name: value}, clear=True), \
                    patch("sys.argv", ["compare.py"]), patch.object(build, "check_build") as check:
                with self.assertRaisesRegex(SystemExit, name) as caught:
                    compare.main()
                self.assertNotIn(value, str(caught.exception))
                check.assert_not_called()

    def test_preserve_normal_java_options(self):
        options = {"JAVA_TOOL_OPTIONS": "-Dfile.encoding=UTF-8 -XX:ActiveProcessorCount=2",
                   "_JAVA_OPTIONS": "-Xmx1200m", "JDK_JAVA_OPTIONS": "-Xms128m"}
        with patch.dict(os.environ, options, clear=True):
            compare.check_java_options()
            self.assertEqual(dict(os.environ), options)

    def test_overflow_flag_applies_to_both_jvms_and_report(self):
        def run(command, folder, log, timeout, output):
            # A system property after -jar would be an application argument.
            jvm = command[:command.index("-jar")]
            switches.append([arg for arg in jvm if arg.startswith("-Dpku.overflow=")])
            log.write_text("", encoding="utf8")
            output.write_text("1: 0", encoding="utf8")
            return {"status": "ok"}

        lab = SimpleNamespace(run=run, prepare=lambda item, inputs, javac: inputs.mkdir(parents=True),
                              parse_output=lambda text: {"1": "0"})
        judge = SimpleNamespace(normalize=lambda rows, case: {"1": {0}},
                                score=lambda rows, expected, case: 2)
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(compare, "lab", lab, create=True), \
                patch.object(compare, "judge", judge, create=True), \
                patch.object(compare.subprocess, "check_output", return_value=""), redirect_stdout(StringIO()):
            source = Path(tmp) / "Example.java"
            source.touch()
            source.with_suffix(".out").write_text("1: 0", encoding="utf8")
            case = {"id": "a1-Example", "entry": "a1.Example", "profile": "a1"}
            lab.case_io = SimpleNamespace(source_case=lambda path: (path.parent, case, [path], {}, {}),
                                          checker=lambda profile: judge)
            judge.validate_expected = lambda expected, case: None
            alternate = source.with_suffix(".overflow.out")
            alternate.write_text("1: 0 .. +0", encoding="utf8")
            for flags, enabled in [([], False), (["--overflow"], True), (["--overflow", "off"], False),
                                   (["--polynomial", "compare", "--overflow", "on"], True)]:
                with self.subTest(flags=flags):
                    switches = []
                    report = Path(tmp) / "report.json"
                    args = compare.parse_args([*flags, "--report", str(report)])
                    item = compare.load_case(source, args.overflow)
                    self.assertEqual(compare.compare([item], args, {}), 0)
                    expected = f"-Dpku.overflow={str(enabled).lower()}"
                    self.assertEqual(switches, [[expected], [expected]])
                    data = json.loads(report.read_text(encoding="utf8"))
                    self.assertIs(data["metadata"]["overflow"], enabled)
                    answer = alternate if enabled else source.with_suffix(".out")
                    for label in ("before", "after"):
                        row = data[label]["a1-Example"]
                        self.assertEqual(row["expected_file"], answer.name)
                        self.assertEqual(row["expected_sha256"], build.file_hash(answer))

    def test_overflow_answers_are_validated_and_optional(self):
        case = {"profile": "a1", "queries": {"1": "sign"}}

        def validate(rows, case):
            if rows.keys() != case["queries"].keys():
                raise ValueError("wrong query")

        checker = SimpleNamespace(validate_expected=validate)
        case_io = SimpleNamespace(source_case=lambda path: (path.parent, case, [path], {}, {}),
                                  checker=lambda profile: checker)
        lab = SimpleNamespace(case_io=case_io, parse_output=lambda text: dict([text.strip().split(": ")]))
        with tempfile.TemporaryDirectory() as tmp, patch.object(compare, "lab", lab, create=True):
            source = Path(tmp) / "Example.java"
            source.with_suffix(".out").write_text("1: +", encoding="utf8")
            self.assertEqual(compare.load_case(source, True)[4], {"1": "+"})
            alternate = source.with_suffix(".overflow.out")
            alternate.write_bytes(b"1: -\r\n")
            self.assertEqual(compare.load_case(source, False)[4], {"1": "+"})
            item = compare.load_case(source, True)
            self.assertEqual(item[4], {"1": "-"})
            self.assertEqual(item[1]["expected_sha256"], build.file_hash(alternate))
            alternate.write_text("2: -", encoding="utf8")
            with self.assertRaisesRegex(ValueError, "wrong query"):
                compare.load_case(source, True)

    def test_limits_in_log_order(self):
        saturation = "SATURATION_LIMIT nodes generated=384 matches=702"
        graph = "GRAPH_LIMIT nodes entries=1024"
        lines = ["[info] " + saturation, "unrelated output", graph, "warning: " + saturation]
        self.assertEqual(compare.limit_messages(lines), [saturation, graph, saturation])

    def test_empty_suite_exits_with_message(self):
        with self.assertRaisesRegex(SystemExit, "No programs found for selected suites"):
            compare.compare([], compare.parse_args([]), {})

    def test_duplicate_program_ids_exit_with_message(self):
        items = [(None, {"id": "a1-Example"}, [], {}, {}) for _ in range(2)]
        with self.assertRaisesRegex(SystemExit, "Duplicate program IDs across selected suites"):
            compare.compare(items, compare.parse_args([]), {})

    def test_combined_suites_include_both_directories(self):
        for loops in ("infer", "verify", "assume"):
            for contracts in (True, False):
                flags = SimpleNamespace(extra=True, case=None, loops=loops, contracts=contracts,
                                        infer_contracts=not contracts)
                suites = {p.parent.parent.name for p in compare.case_paths(flags)}
                self.assertEqual(suites, {"loops", "contracts"})

    def test_score_does_not_reward_invalid_narrowing(self):
        case = {"id": "a1-example", "queries": {"1": "sign", "2": "points"}}
        inputs = [(None, case, [], {}, {"1": "0", "2": "1"})]
        old = {"1": {0, 1}, "2": {1, 2}}
        new = {"1": {1}, "2": {1}}
        rows = {
            "before": dict(rows={"1": "+0", "2": "1 2"}, score=2, seconds=0, limits=[]),
            "after": dict(rows={"1": "+", "2": "1"}, score=1, seconds=0, limits=[]),
        }

        def point_bounds(value, current_case):
            self.assertIs(current_case, case)
            self.assertEqual(value, "1")
            return {1}, {1, 2}

        judge = SimpleNamespace(bounds=lambda s: ({0}, {0, 1}), point_bounds=point_bounds)
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            flags = SimpleNamespace(jobs=1, polynomial="off", loops=None, contracts=False,
                                    infer_contracts=False, report=report)
            with patch.object(compare, "run_case", return_value=(rows, {"before": old, "after": new})), \
                    patch.object(compare, "metadata", return_value={}), \
                    patch.object(compare, "judge", judge, create=True), redirect_stdout(StringIO()):
                self.assertEqual(compare.compare(inputs, flags, {}), 1)
            summary = json.loads(report.read_text(encoding="utf8"))["summary"]
            self.assertEqual(summary["improved"], 1)
            self.assertEqual(summary["invalid_narrower"], 1)
            self.assertEqual(summary["failed_after"], 1)
            self.assertEqual(summary["failed_before"], 0)

    def test_modified_public_fixture(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / ".revision").write_text(build.REVISION)
            fixture = root / "tests" / "example.out"
            fixture.parent.mkdir()
            fixture.write_bytes(b"1: +")
            digest = build.digest(json.dumps({"tests/example.out": build.file_hash(fixture)},
                                             separators=(",", ":")).encode())
            with patch.multiple(build, HANDOUT=root, PINNED_INPUTS=digest):
                build.check_handout({})
                fixture.write_bytes(b"1: -")
                with self.assertRaisesRegex(SystemExit, "Pinned"):
                    build.check_handout({})

    def test_stale_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jar, manifest = root / "test.jar", root / "manifest.json"
            jar.write_bytes(b"test jar")
            sources = root / build.PACKAGE
            sources.mkdir(parents=True)
            java = sources / "Foo.java"
            java.write_bytes(b"class Foo {}")
            with patch.multiple(build, ROOT=root, JAR=jar, MANIFEST=manifest), \
                    patch.object(build, "check_handout"):
                data = dict(revision=build.REVISION, handout_sha256=build.PINNED_INPUTS,
                            sources=build.source_hashes(), jar_sha256=build.file_hash(jar))
                manifest.write_text(json.dumps(data))
                self.assertEqual(build.check_build(), data)
                java.write_bytes(b"class Foo { }")
                with self.assertRaisesRegex(SystemExit, "stale"):
                    build.check_build()
                java.write_bytes(b"class Foo {}")
                jar.write_bytes(b"another jar")
                with self.assertRaisesRegex(SystemExit, "stale"):
                    build.check_build()
                jar.write_bytes(b"test jar")
                (sources / "New.java").write_bytes(b"class New {}")
                with self.assertRaisesRegex(SystemExit, "stale"):
                    build.check_build()


if __name__ == "__main__":
    unittest.main()
