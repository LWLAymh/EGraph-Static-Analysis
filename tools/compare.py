"""Compare the same Tai-e analyzer with and without the E-graph extension."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HANDOUT = ROOT / "build/handout"
JAR = HANDOUT / "Tai-e/build/tai-e-all-0.5.5-SNAPSHOT.jar"


def annotations(source, override):
    """Comments disappear in bytecode. Pass the line mapping to the analyzer separately."""
    sidecar = override or ROOT / "experiments/hints" / source.parent.name / (source.stem + ".inv")
    if override or (HANDOUT in source.parents and sidecar.is_file()):
        return sidecar.read_text(encoding="utf-8")
    pending, mapped = [], []
    for line, text in enumerate(source.read_text(encoding="utf-8").splitlines(), 1):
        stripped = text.strip()
        match = re.fullmatch(r"//@\s*invariant\s+(.+)", stripped)
        if match:
            pending.append(match.group(1))
        elif pending and stripped and not stripped.startswith("//"):
            if not re.match(r"(while|for)\s*\(", stripped):
                raise ValueError(f"{source}:{line}: expected while or for after invariant")
            mapped.extend(f"{line}: {expr}" for expr in pending)
            pending.clear()
    if pending:
        raise ValueError(f"{source}: annotation without loop")
    return "\n".join(mapped)


def contracts(source, override):
    """Map clauses to unambiguous method names. Java binds them to the actual IR."""
    sidecar = override or ROOT / "experiments/hints" / source.parent.name / (source.stem + ".spec")
    if override or (HANDOUT in source.parents and sidecar.is_file()):
        return sidecar.read_text(encoding="utf-8")
    pending, mapped = [], []
    for number, line in enumerate(source.read_text(encoding="utf-8").splitlines(), 1):
        text = line.strip()
        match = re.fullmatch(r"//@\s*((?:requires?|ensures?)\b.*)", text)
        if match:
            pending.append(match[1].removesuffix(";"))
        elif pending and text and not text.startswith("//"):
            method = re.match(r"(?:(?:public|protected|private|final|static)\s+)*int\s+([\w$]+)\s*\(", text)
            if not method:
                raise ValueError(f"{source}:{number}: expected int method after contract")
            mapped.extend(f"{method[1]}: {clause}" for clause in pending)
            pending.clear()
    if pending:
        raise ValueError(f"{source}: contract without method")
    return "\n".join(mapped)


def run_case(item, work, mode, override, verify, spec):
    _, case, _, _, expected = item
    folder = work / case["id"]
    inputs = folder / "input"
    lab.prepare(item, inputs, "javac")
    measurements = {}
    normalized = {}
    hints = folder / "loops.inv"
    if mode:
        hints.write_text(annotations(item[2][0], override), encoding="utf-8")
    declarations = folder / "contracts.spec"
    if verify:
        declarations.write_text(contracts(item[2][0], spec), encoding="utf-8")
    for label, enabled in (("before", "true" if mode or verify else "false"), ("after", "true")):
        output = folder / (label + ".txt")
        log = folder / (label + ".log")
        command = [
            "java", "-XX:ActiveProcessorCount=2", "-Dfile.encoding=UTF-8",
            "-Dpku.egraph=" + enabled, "-jar", str(JAR), "-a", "pku-course",
            "--output", str(output), "-cp", str(inputs / "classes"), "-m", case["entry"],
        ]
        if mode and label == "after":
            command[1:1] = ["-Dpku.loops=" + mode, "-Dpku.hints=" + str(hints)]
        if verify and label == "after":
            command.insert(1, "-Dpku.contracts=" + str(declarations))
        status = lab.run(command, folder, log, 60, output)
        if status["status"] != "ok":
            tail = log.read_text(encoding="utf-8", errors="replace")[-1200:] if log.exists() else ""
            raise RuntimeError(f"{case['id']} ({label}) {status}\n{tail}")
        rows = lab.parse_output(output.read_text(encoding="utf-8"))
        normalized[label] = judge.normalize(rows, case)
        measurements[label] = {"score": judge.score(rows, expected, case), "rows": rows}
    if mode or verify:
        lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
        for active, key, prefix in ((mode, "invariants", "INVARIANT "),
                                    (verify, "contracts", "CONTRACT "),
                                    (verify, "skipped", "CONTRACT_CALL ")):
            if active:
                measurements["after"][key] = [line[line.index(prefix):] for line in lines if prefix in line]
    return measurements, normalized


def compare(items, jobs, report, mode, override, verify, spec):
    results = {"before": {}, "after": {}}
    changes = []
    queries = regressions = failed = 0
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        pairs = pool.map(lambda item: run_case(item, Path(tmp), mode, override, verify, spec), items)
        for item, (pair, normalized) in zip(items, pairs):
            name = item[1]["id"]
            for key in results:
                results[key][name] = pair[key]
            for category in ("invariants", "contracts", "skipped"):
                for message in pair["after"].get(category, []):
                    print(name, message, flush=True)
            if pair["after"]["score"] != 2:
                failed += 1
                print("Failed expected bounds:", name)
            old, new = normalized["before"], normalized["after"]
            queries += len(old)
            for key in old:
                if old[key] == new[key]:
                    continue
                improved = new[key] < old[key]
                if not improved:
                    regressions += 1
                changes.append((name, key, pair["before"]["rows"][key],
                                pair["after"]["rows"][key], "narrower" if improved else "regression"))
    print("Program | Query | Before | After | Change")
    for row in changes:
        print(*row, sep=" | ")
    summary = dict(programs=len(items), queries=queries, improved=len(changes) - regressions,
                   unchanged=queries - len(changes), regressions=regressions, failed=failed)
    print(json.dumps(summary))
    if report:
        report.parent.mkdir(parents=True, exist_ok=True)
        report.write_text(json.dumps(dict(summary=summary, **results), indent=2) + "\n", encoding="utf-8")
    return int(bool(failed or regressions))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", action="store_true", help="Use the project examples instead of A1–A5")
    parser.add_argument("--jobs", type=int, default=3, help="Parallel programs (default 3)")
    parser.add_argument("--report", type=Path, help="Save per-query answers and summary as JSON")
    parser.add_argument("--loops", choices=["assume", "verify"], help="Compare plain E-graph with loop annotations")
    parser.add_argument("--case", type=Path, help="Single .java file with adjacent .out")
    parser.add_argument("--hints", type=Path, help="Override comments with a line-numbered .inv file")
    parser.add_argument("--contracts", action="store_true", help="Verify and apply E-graph function contracts")
    parser.add_argument("--spec", type=Path, help="Override function annotations for --case with a .spec file")
    args = parser.parse_args()
    if args.spec and not (args.case and args.contracts):
        parser.error("--spec requires --case and --contracts")
    if args.hints and not (args.case and args.loops):
        parser.error("--hints requires --case and --loops")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not JAR.is_file():
        parser.error("Run python tools/build.py first.")
    global lab, judge
    sys.path.insert(0, str(HANDOUT / "script"))
    import test as lab
    import judge_analysis as judge
    source = ROOT / "experiments" if args.extra else HANDOUT / "tests"
    if args.extra and args.contracts:
        source = source / "contracts"
    elif args.extra and args.loops:
        source = source / "loops"
    paths = [args.case.resolve()] if args.case else sorted(source.glob("a[1-5]/*.java"))
    items = [lab.load_case(p) for p in paths]
    if not items:
        parser.error(f"No programs found under {source}")
    return compare(items, args.jobs, args.report, args.loops, args.hints, args.contracts, args.spec)


if __name__ == "__main__":
    sys.exit(main())
