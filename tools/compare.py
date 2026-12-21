"""Compare E-graph analysis, annotations or polynomial optimization on identical inputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
from pathlib import Path
import sys
import tempfile
import time

if __package__:
    from . import build
else:
    import build

ROOT, HANDOUT, JAR = build.ROOT, build.HANDOUT, build.JAR


def check_java_options():
    """Prevent inherited JVM properties from changing either side of a comparison."""
    # HotSpot applies _JAVA_OPTIONS after command-line flags. Other option
    # sources can supply omitted properties, e.g. a contract in the baseline.
    for name in ("_JAVA_OPTIONS", "JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS"):
        options = os.environ.get(name, "").replace('"', '').replace("'", "")
        if re.search(r"(?:^|\s)-Dpku\.", options):
            raise SystemExit(f"Remove -Dpku.* options from {name} before comparing analyzers.")


def limit_messages(lines):
    """Keep both proof budgets and the hard graph capacity in log order."""
    return [match[0] for line in lines
            if (match := re.search(r"\b(?:SATURATION_LIMIT|GRAPH_LIMIT) .+", line))]


def metadata(options, artifact):
    """Keep identity and settings even when the working tree has local edits."""
    def git(*args):
        try:
            return subprocess.check_output(["git", *args], cwd=ROOT, text=True,
                                           stderr=subprocess.DEVNULL).strip()
        except (OSError, subprocess.CalledProcessError):
            return None

    status = git("status", "--porcelain", "--untracked-files=normal")
    limits = {name: getattr(options, "saturation_" + name) for name in ("nodes", "rounds", "matches")}
    return dict(git_commit=git("rev-parse", "HEAD"), git_dirty=None if status is None else bool(status),
                analyzer=artifact, compare_sha256=build.file_hash(Path(__file__)),
                saturation=limits, jobs=options.jobs, overflow=options.overflow)


def case_paths(options):
    if options.case:
        return [options.case.resolve()]
    if not options.extra:
        suites = [HANDOUT / "tests"]
    else:
        source = ROOT / "experiments"
        suites = []
        if options.loops:
            suites.append(source / "loops")
        if options.contracts or options.infer_contracts:
            suites.append(source / "contracts")
        if not suites:
            suites.append(source)
    return sorted(p for s in suites for p in s.glob("a[1-5]/*.java"))


def load_case(source, overflow):
    """Keep the course loader's validation and allow a Java-int answer file."""
    folder, case, files, locations, _ = lab.case_io.source_case(source)
    answer = files[0].with_suffix(".out")
    if overflow:
        alternate = files[0].with_suffix(".overflow.out")
        if alternate.exists() or alternate.is_symlink():
            answer = alternate
    if answer.is_symlink():
        raise ValueError(f"Expected a regular answer file: {answer}")
    # Read once so the report always identifies the exact input to the scorer.
    raw = answer.read_bytes()
    expected = lab.parse_output(raw.decode("utf-8"))
    lab.case_io.checker(case["profile"]).validate_expected(expected, case)
    case = dict(case, expected_file=answer.name, expected_sha256=build.digest(raw))
    return folder, case, files, locations, expected


def classify(old, new, lower, upper):
    """A narrower set that violates the oracle must not inflate precision gains."""
    if new == old:
        return "unchanged"
    if not new < old:
        return "regression"
    return "narrower" if lower <= new <= upper else "invalid_narrower"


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
    files = {p.name: build.file_hash(p) for p in item[2]}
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
            f"-Dpku.overflow={str(options.overflow).lower()}",
            f"-Dpku.polynomial={str(polynomial).lower()}", "-jar", str(JAR), "-a", "pku-course",
            "--output", str(output), "-cp", str(inputs / "classes"), "-m", case["entry"],
        ]
        if enabled and not polynomial:
            for name in ("nodes", "matches", "rounds"):
                value = getattr(options, "saturation_" + name)
                command.insert(1, f"-Dpku.saturation.{name}={value}")
        if mode and annotated:
            command.insert(1, "-Dpku.loops=" + mode)
            if mode != "infer":
                command.insert(1, "-Dpku.hints=" + str(hints))
        if annotated and options.contracts:
            command.insert(1, "-Dpku.contracts=" + str(declarations))
        if not (annotated and mode):
            command.insert(1, "-Dpku.loops=off")
        command.insert(1, "-Dpku.inferContracts=" + str(annotated and options.infer_contracts).lower())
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
                                            polynomial=enabled and polynomial,
                                            source_sha256=files, expected_file=case["expected_file"],
                                            expected_sha256=case["expected_sha256"],
                                            hints_sha256=build.file_hash(hints) if annotated and hints.is_file() else None,
                                            spec_sha256=build.file_hash(declarations)
                                            if annotated and declarations.is_file() else None)
        result["limits"] = limit_messages(lines)
        for active, key, prefix in ((annotated and mode, "invariants", "INVARIANT "),
                                    (annotated and verify, "contracts", "CONTRACT "),
                                    (annotated and verify, "skipped", "CONTRACT_CALL ")):
            if active:
                result[key] = [line[line.index(prefix):] for line in lines if prefix in line]
    return measurements, normalized


def compare(items, options, artifact):
    if not items:
        raise SystemExit("No programs found for selected suites")
    if len({item[1]["id"] for item in items}) != len(items):
        raise SystemExit("Duplicate program IDs across selected suites")
    report = options.report
    if options.polynomial == "compare":
        print("Before = pure E-graph | After = E-graph with polynomial optimization")
    results = {"before": {}, "after": {}}
    changes = []
    queries = regressions = invalid_narrower = 0
    failures = dict(before=0, after=0)
    run_info = metadata(options, artifact) if report else None
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(options.jobs) as pool:
        pairs = pool.map(lambda item: run_case(item, Path(tmp), options), items)
        for item, (pair, normalized) in zip(items, pairs):
            name = item[1]["id"]
            for key in results:
                results[key][name] = pair[key]
                seen = set()
                for message in pair[key]["limits"]:
                    kind = message.split(" ", 1)[0]
                    if kind not in seen:
                        print(name, key, message, flush=True)
                        seen.add(kind)
                for category in ("invariants", "contracts", "skipped"):
                    for message in pair[key].get(category, []):
                        print(name, key, message, flush=True)
                if pair[key]["score"] != 2:
                    failures[key] += 1
                    print(f"{key} failed expected bounds:", name)
            old, new = normalized["before"], normalized["after"]
            queries += len(old)
            for key in old:
                if old[key] == new[key]:
                    continue
                case, expected = item[1], item[4][key]
                bounds = (judge.bounds(expected) if case["queries"][key] == "sign"
                          else judge.point_bounds(expected, case))
                change = classify(old[key], new[key], *bounds)
                regressions += change == "regression"
                invalid_narrower += change == "invalid_narrower"
                changes.append((name, key, pair["before"]["rows"][key],
                                pair["after"]["rows"][key], change))
    print("Program | Query | Before | After | Change")
    for row in changes:
        print(*row, sep=" | ")
    summary = dict(programs=len(items), queries=queries,
                   improved=len(changes) - regressions - invalid_narrower, invalid_narrower=invalid_narrower,
                   unchanged=queries - len(changes), regressions=regressions,
                   failed_before=failures["before"], failed_after=failures["after"], failed=failures["after"])
    for label, cases in results.items():
        seconds = sum(case["seconds"] for case in cases.values())
        limited = sum(bool(case["limits"]) for case in cases.values())
        print(f"{label}: {seconds:.2f}s summed JVM time, {limited} programs hit a saturation or graph limit")
    print(json.dumps(summary))
    if report:
        report.parent.mkdir(parents=True, exist_ok=True)
        data = dict(summary=summary, metadata=run_info, changes=changes,
                    polynomial=options.polynomial, loops=options.loops,
                    infer_contracts=options.infer_contracts, contracts=options.contracts, **results)
        report.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return int(bool(failures["after"] or regressions or invalid_narrower))


def parse_args(argv=None):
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
    parser.add_argument("--overflow", choices=["off", "on"], nargs="?", const="on", default="off",
                        help="Model Java int overflow in both runs (default off). "
                             "When enabled, prefer a matching .overflow.out over .out.")
    parser.add_argument("--saturation-nodes", type=int, default=384, help="Generated nodes per graph (0..512, default 384)")
    parser.add_argument("--saturation-rounds", type=int, default=8, help="Rounds per saturation (default 8)")
    parser.add_argument("--saturation-matches", type=int, default=100000, help="Match attempts per graph (default 100000)")
    args = parser.parse_args(argv)
    args.overflow = args.overflow == "on"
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
    return args


def main():
    args = parse_args()
    check_java_options()
    artifact = build.check_build()
    global lab, judge
    sys.path.insert(0, str(HANDOUT / "script"))
    import test as lab
    import judge_analysis as judge
    paths = case_paths(args)
    items = [load_case(p, args.overflow) for p in paths]
    return compare(items, args, artifact)


if __name__ == "__main__":
    sys.exit(main())
