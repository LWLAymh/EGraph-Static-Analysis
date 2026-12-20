"""Compare the same Tai-e analyzer with and without the E-graph extension."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HANDOUT = ROOT / "build/handout"
JAR = HANDOUT / "Tai-e/build/tai-e-all-0.5.5-SNAPSHOT.jar"


def run_case(item, work):
    _, case, _, _, expected = item
    folder = work / case["id"]
    inputs = folder / "input"
    lab.prepare(item, inputs, "javac")
    measurements = {}
    normalized = {}
    for label, enabled in (("before", "false"), ("after", "true")):
        output = folder / (label + ".txt")
        log = folder / (label + ".log")
        command = [
            "java", "-XX:ActiveProcessorCount=2", "-Dfile.encoding=UTF-8",
            "-Dpku.egraph=" + enabled, "-jar", str(JAR), "-a", "pku-course",
            "--output", str(output), "-cp", str(inputs / "classes"), "-m", case["entry"],
        ]
        status = lab.run(command, folder, log, 60, output)
        if status["status"] != "ok":
            tail = log.read_text(encoding="utf-8", errors="replace")[-1200:] if log.exists() else ""
            raise RuntimeError(f"{case['id']} ({label}) {status}\n{tail}")
        rows = lab.parse_output(output.read_text(encoding="utf-8"))
        normalized[label] = judge.normalize(rows, case)
        measurements[label] = {"score": judge.score(rows, expected, case), "rows": rows}
    return measurements, normalized


def compare(items, jobs, report):
    results = {"before": {}, "after": {}}
    changes = []
    queries = regressions = failed = 0
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        pairs = pool.map(lambda item: run_case(item, Path(tmp)), items)
        for item, (pair, normalized) in zip(items, pairs):
            name = item[1]["id"]
            for key in results:
                results[key][name] = pair[key]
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
    print("Program | Query | Baseline | E-graph | Change")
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
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not JAR.is_file():
        parser.error("Run python tools/build.py first.")
    global lab, judge
    sys.path.insert(0, str(HANDOUT / "script"))
    import test as lab
    import judge_analysis as judge
    source = ROOT / "experiments" if args.extra else HANDOUT / "tests"
    items = [lab.load_case(p) for p in sorted(source.glob("a[1-5]/*.java"))]
    if not items:
        parser.error(f"No programs found under {source}")
    return compare(items, args.jobs, args.report)


if __name__ == "__main__":
    sys.exit(main())
