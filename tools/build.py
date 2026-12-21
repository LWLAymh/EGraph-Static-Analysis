"""Build the analysis in a disposable copy of a pinned Tai-e course distribution."""
import argparse
import hashlib
import json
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

HANDOUT = BUILD / "handout"
PACKAGE = Path("src/main/java/pku")
JAR = HANDOUT / "Tai-e/build/tai-e-all-0.5.5-SNAPSHOT.jar"
MANIFEST = BUILD / "analyzer.json"
# SHA-256 of the inputs below in `git archive --format=zip REVISION handout`.
# The entry point is restored in memory before hashing the exported copy.
PINNED_INPUTS = "bf5812ecdd0e2adc47f58de7881efad1ca75640343da1978b81d8fdca80ebb1e"
OLD = b"new TrivialSolver().solve()"
NEW = b"new MySolver().solve()"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return digest(path.read_bytes())


def source_hashes():
    return {p.name: file_hash(p) for p in sorted((ROOT / PACKAGE).glob("*.java"))}


def check_handout(copied):
    """Validate the pinned framework, compiler inputs, scorer and public tests."""
    marker = HANDOUT / ".revision"
    if not marker.is_file() or marker.read_text().strip() != REVISION:
        raise SystemExit("Unexpected handout revision. Move build/handout aside and rebuild.")
    inputs = {}
    for root in ("tests", "script", "benchmark", "Tai-e/src/main", "Tai-e/gradle", "Tai-e/lib",
                 "Tai-e/config", "Tai-e/buildSrc/src"):
        for path in (HANDOUT / root).rglob("*"):
            if not path.is_file() or "__pycache__" in path.parts:
                continue
            if path.parent == HANDOUT / "Tai-e" / PACKAGE:
                if path.name == "CourseAnalysis.java":
                    data = path.read_bytes().replace(b"\r\n", b"\n").replace(NEW, OLD)
                    inputs[path.relative_to(HANDOUT).as_posix()] = digest(data)
                    continue
                if path.name in copied:
                    continue
            inputs[path.relative_to(HANDOUT).as_posix()] = file_hash(path)
    for name in ("gradlew", "gradlew.bat", "build.gradle.kts", "gradle.properties",
                 "settings.gradle.kts", "buildSrc/build.gradle.kts", "buildSrc/settings.gradle.kts"):
        path = HANDOUT / "Tai-e" / name
        if path.is_file():
            inputs["Tai-e/" + name] = file_hash(path)
    if digest(json.dumps(inputs, sort_keys=True, separators=(",", ":")).encode()) != PINNED_INPUTS:
        raise SystemExit("Pinned handout inputs changed. Move build/handout aside and rebuild.")


def read_manifest():
    if not MANIFEST.is_file():
        return {}
    try:
        data = json.loads(MANIFEST.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("sources"), dict):
            return data
    except (OSError, ValueError):
        pass
    raise SystemExit("Invalid build/analyzer.json. Move it aside and rebuild.")


def check_build():
    """Do not silently compare an older or externally replaced analyzer."""
    data = read_manifest()
    if (not JAR.is_file() or data.get("revision") != REVISION
            or data.get("handout_sha256") != PINNED_INPUTS
            or data.get("sources") != source_hashes() or data.get("jar_sha256") != file_hash(JAR)):
        raise SystemExit("Missing or stale analyzer. Run python tools/build.py first.")
    check_handout(data["sources"])
    return data


def prepare(source, offline):
    """Export committed handout files only. Never build in the user's checkout."""
    dest = HANDOUT
    if dest.exists():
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
    package = framework / PACKAGE
    sources = source_hashes()
    previous = read_manifest().get("sources", {})
    check_handout(sources.keys() | previous.keys() | {"EGraphGuards.java"})
    entry = package / "CourseAnalysis.java"
    code = entry.read_bytes()
    if OLD in code:
        entry.write_bytes(code.replace(OLD, NEW))
    # Drop retired files only from the disposable package, never from the checkout.
    for path in package.glob("*.java"):
        if path.name in sources:
            continue
        if path.name in previous and file_hash(path) != previous[path.name]:
            raise SystemExit(f"Modified retired source {path}. Move it aside before rebuilding.")
        if path.name in previous or path.name == "EGraphGuards.java":
            path.unlink()
    for filename in sources:
        shutil.copyfile(ROOT / PACKAGE / filename, package / filename)
    if any(file_hash(package / name) != sha for name, sha in sources.items()):
        raise SystemExit("Analyzer sources changed during the copy. Please rerun the build.")
    wrapper = framework / ("gradlew.bat" if os.name == "nt" else "gradlew")
    command = [str(wrapper), "fatJar"]
    if args.offline:
        command.append("--offline")
    subprocess.run(command, cwd=framework, check=True)
    if not JAR.is_file():
        raise SystemExit("Expected Tai-e JAR was not generated.")
    data = dict(revision=REVISION, handout_sha256=PINNED_INPUTS, sources=sources, jar_sha256=file_hash(JAR))
    MANIFEST.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print("Analyzer ready at", JAR)


if __name__ == "__main__":
    main()
