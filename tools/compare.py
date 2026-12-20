"""Compare E-graph analysis, annotations or polynomial optimization on identical inputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import sys
import tempfile
import time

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
        match = re.fullmatch(r"//@\s*(invariant|ghost|update)\b(.*)", stripped)
        if match:
            kind, body = match.groups()
            body = body.strip()
            if not body:
                raise ValueError(f"{source}:{line}: empty {kind} annotation")
            pending.append(body if kind == "invariant" else f"{kind} {body}")
        elif pending and stripped and not stripped.startswith("//"):
            if not re.match(r"(while|for)\s*\(", stripped):
                raise ValueError(f"{source}:{line}: expected while or for after loop annotations")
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


def run_case(item, work, options):
    mode = options.loops
    verify = options.contracts or options.infer_contracts
    paired = options.polynomial == "compare"
    _, case, _, _, expected = item
    folder = work / case["id"]
    inputs = folder / "input"
    lab.prepare(item, inputs, "javac")
    measurements = {}
    normalized = {}
    hints = folder / "loops.inv"
    if mode and mode != "infer":
        hints.write_text(annotations(item[2][0], options.hints), encoding="utf-8")
    declarations = folder / "contracts.spec"
    if options.contracts:
        declarations.write_text(contracts(item[2][0], options.spec), encoding="utf-8")
    for label in ("before", "after"):
        annotated = paired or label == "after"
        enabled = bool(annotated or mode or verify)
        polynomial = label == "after" if paired else options.polynomial == "on"
        output = folder / (label + ".txt")
        log = folder / (label + ".log")
        command = [
            "java", "-XX:ActiveProcessorCount=2", "-Dfile.encoding=UTF-8",
            f"-Dpku.egraph={str(enabled).lower()}",
            f"-Dpku.polynomial={str(polynomial).lower()}", "-jar", str(JAR), "-a", "pku-course",
            "--output", str(output), "-cp", str(inputs / "classes"), "-m", case["entry"],
        ]
        if enabled and not polynomial:
            for name in ("nodes", "matches", "rounds"):
                value = getattr(options, "saturation_" + name)
                if value is not None:
                    command.insert(1, f"-Dpku.saturation.{name}={value}")
        if mode and annotated:
            command.insert(1, "-Dpku.loops=" + mode)
            if mode != "infer":
                command.insert(1, "-Dpku.hints=" + str(hints))
        if annotated and options.contracts:
            command.insert(1, "-Dpku.contracts=" + str(declarations))
        if annotated and options.infer_contracts:
            command.insert(1, "-Dpku.inferContracts=true")
        start = time.perf_counter()
        status = lab.run(command, folder, log, 60, output)
        elapsed = time.perf_counter() - start
        if status["status"] != "ok":
            tail = log.read_text(encoding="utf-8", errors="replace")[-1200:] if log.exists() else ""
            raise RuntimeError(f"{case['id']} ({label}) {status}\n{tail}")
        rows = lab.parse_output(output.read_text(encoding="utf-8"))
        normalized[label] = judge.normalize(rows, case)
        lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
        result = measurements[label] = dict(score=judge.score(rows, expected, case), rows=rows,
                                            seconds=round(elapsed, 3), egraph=enabled,
                                            polynomial=enabled and polynomial)
        for active, key, prefix in ((True, "limits", "SATURATION_LIMIT "),
                                    (annotated and mode, "invariants", "INVARIANT "),
                                    (annotated and verify, "contracts", "CONTRACT "),
                                    (annotated and verify, "skipped", "CONTRACT_CALL ")):
            if active:
                result[key] = [line[line.index(prefix):] for line in lines if prefix in line]
    return measurements, normalized


def compare(items, options):
    report = options.report
    if options.polynomial == "compare":
        print("Before = pure E-graph | After = E-graph with polynomial optimization")
    results = {"before": {}, "after": {}}
    changes = []
    queries = regressions = failed = 0
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(options.jobs) as pool:
        pairs = pool.map(lambda item: run_case(item, Path(tmp), options), items)
        for item, (pair, normalized) in zip(items, pairs):
            name = item[1]["id"]
            for key in results:
                results[key][name] = pair[key]
                if pair[key]["limits"]:
                    print(name, key, pair[key]["limits"][0], flush=True)
                for category in ("invariants", "contracts", "skipped"):
                    for message in pair[key].get(category, []):
                        print(name, key, message, flush=True)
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
    for label, cases in results.items():
        seconds = sum(case["seconds"] for case in cases.values())
        limited = sum(bool(case["limits"]) for case in cases.values())
        print(f"{label}: {seconds:.2f}s summed JVM time, {limited} programs hit a saturation limit")
    print(json.dumps(summary))
    if report:
        report.parent.mkdir(parents=True, exist_ok=True)
        data = dict(summary=summary, polynomial=options.polynomial, loops=options.loops,
                    infer_contracts=options.infer_contracts, contracts=options.contracts, **results)
        report.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return int(bool(failed or regressions))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", action="store_true", help="Use the project examples instead of A1–A5")
    parser.add_argument("--jobs", type=int, default=3, help="Parallel programs (default 3)")
    parser.add_argument("--report", type=Path, help="Save per-query answers and summary as JSON")
    parser.add_argument("--loops", choices=["assume", "verify", "infer"],
                        help="Assume or verify loop annotations, or infer invariants from IR")
    parser.add_argument("--case", type=Path, help="Single .java file with adjacent .out")
    parser.add_argument("--hints", type=Path, help="Override comments with a line-numbered .inv file")
    functions = parser.add_mutually_exclusive_group()
    functions.add_argument("--contracts", action="store_true", help="Verify and apply E-graph function contracts")
    functions.add_argument("--infer-contracts", action="store_true",
                           help="Infer function summaries from IR without reading contracts")
    parser.add_argument("--spec", type=Path, help="Override function annotations for --case with a .spec file")
    parser.add_argument("--polynomial", choices=["off", "on", "compare"], nargs="?", const="on", default="off",
                        help="Pure saturation (off, default), polynomial optimization (on), or compare both")
    parser.add_argument("--saturation-nodes", type=int, help="Generated nodes per graph (0..512, default 384)")
    parser.add_argument("--saturation-rounds", type=int, help="Rounds per saturation (default 8)")
    parser.add_argument("--saturation-matches", type=int, help="Match attempts per graph (default 100000)")
    args = parser.parse_args()
    if args.saturation_nodes is not None and not 0 <= args.saturation_nodes <= 512:
        parser.error("--saturation-nodes must be in 0..512")
    for name in ("rounds", "matches"):
        value = getattr(args, "saturation_" + name)
        if value is not None and not 1 <= value <= 2147483647:
            parser.error(f"--saturation-{name} must be a positive Java int")
    if args.spec and not (args.case and args.contracts):
        parser.error("--spec requires --case and --contracts")
    if args.hints and not (args.case and args.loops in ("assume", "verify")):
        parser.error("--hints requires --case and --loops assume or verify")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not JAR.is_file():
        parser.error("Run python tools/build.py first.")
    global lab, judge
    sys.path.insert(0, str(HANDOUT / "script"))
    import test as lab
    import judge_analysis as judge
    source = ROOT / "experiments" if args.extra else HANDOUT / "tests"
    suites = [source]
    if args.extra and args.infer_contracts and args.loops == "infer":
        suites = [source / "loops", source / "contracts"]
    elif args.extra and (args.contracts or args.infer_contracts):
        suites = [source / "contracts"]
    elif args.extra and args.loops:
        suites = [source / "loops"]
    paths = [args.case.resolve()] if args.case else sorted(p for s in suites for p in s.glob("a[1-5]/*.java"))
    items = [lab.load_case(p) for p in paths]
    if not items:
        parser.error(f"No programs found under {source}")
    return compare(items, args)


if __name__ == "__main__":
    sys.exit(main())
