"""Build the analysis in a disposable copy of a pinned Tai-e course distribution."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"
UPSTREAM = "https://github.com/Flying2019/sa-lab-handout.git"
REVISION = "701310fe946ce4816132a924f26eed3f10f8fa52"


def prepare(source, offline):
    """Export committed handout files only. Never build in the user's checkout."""
    dest = BUILD / "handout"
    if dest.exists():
        if not (dest / ".revision").is_file() or (dest / ".revision").read_text().strip() != REVISION:
            raise SystemExit("Move build/handout aside and rerun to refresh the framework.")
        return dest
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        tmp = Path(tmp)
        if source is None:
            if offline:
                raise SystemExit("First offline build requires --source PATH to the course Git checkout.")
            source = tmp / "repo"
            subprocess.run(["git", "init", "--quiet", "--bare", source], check=True)
            subprocess.run(["git", "-C", source, "fetch", "--depth=1", "--no-tags",
                            UPSTREAM, REVISION], check=True)
        archive = tmp / "course.zip"
        subprocess.run(["git", "-C", source, "archive", "--format=zip",
                        f"--output={archive}", REVISION, "handout"], check=True)
        with ZipFile(archive) as files:
            files.extractall(BUILD)
        (dest / "Tai-e/gradlew").chmod(0o755)
        (dest / ".revision").write_text(REVISION + "\n", encoding="ascii")
    return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Local course Git checkout containing the pinned commit")
    parser.add_argument("--offline", action="store_true", help="Use the local Git and Gradle caches")
    args = parser.parse_args()
    BUILD.mkdir(exist_ok=True)
    framework = prepare(args.source, args.offline) / "Tai-e"
    package = framework / "src/main/java/pku"
    entry = package / "CourseAnalysis.java"
    code = entry.read_text(encoding="utf-8")
    old, new = "new TrivialSolver().solve()", "new MySolver().solve()"
    if old in code:
        entry.write_text(code.replace(old, new), encoding="utf-8")
    elif new not in code:
        raise SystemExit("Unexpected CourseAnalysis entry point in build/handout.")
    # Earlier builds copied the retired interval helper into the disposable checkout.
    (package / "EGraphGuards.java").unlink(missing_ok=True)
    for filename in ("MySolver.java", "IntEGraph.java",
                     "Expr.java", "CandidateTerms.java", "GhostVariables.java",
                     "LoopHint.java", "InvariantVerifier.java", "LoopInference.java",
                     "FunctionContract.java", "ContractVerifier.java", "ContractInference.java"):
        shutil.copyfile(ROOT / "src/main/java/pku" / filename, package / filename)
    wrapper = framework / ("gradlew.bat" if os.name == "nt" else "gradlew")
    command = [str(wrapper), "fatJar"]
    if args.offline:
        command.append("--offline")
    subprocess.run(command, cwd=framework, check=True)
    jar = framework / "build/tai-e-all-0.5.5-SNAPSHOT.jar"
    if not jar.is_file():
        raise SystemExit("Expected Tai-e JAR was not generated.")
    print("Analyzer ready at", jar)


if __name__ == "__main__":
    main()
