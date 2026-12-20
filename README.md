# EGraph Static Analysis

[简体中文](README_zh.md) · [Quick start](#quick-start) · [Results](#measure-precision) · [Architecture](docs/architecture.md) · [Examples](experiments)

**What can a static analyzer say about `a - a` if it knows nothing about the sign of `a`?** If it remembers that both operands denote the same value, it can prove the result is zero.

This project adds **e-graph reasoning** to a Java 17 sign and points-to analyzer built for Lab A of [sa-lab-handout](https://github.com/Flying2019/sa-lab-handout). It uses [Tai-e](https://github.com/pascal-lab/Tai-e) IR to track equalities across assignments, calls and heap reads. Optional loop invariants and function contracts let the analyzer check relationships that can otherwise disappear at control-flow joins or recursive calls.

On the 75 public A1–A5 programs, enabling the e-graph narrowed **20 of 258 queries**. Verified loop annotations narrowed **2 more**. Both the baseline and the extended analyzer scored **150/150**. [Why compare query sets?](#measure-precision)

## Quick start

### Run the analyzer on one program

Install Git, Python 3.10+ and JDK 17. Make sure `java` and `javac` are on your `PATH`. Use `python3` if that is your Python command.

```sh
git clone https://github.com/LWLAymh/EGraph-Static-Analysis.git
cd EGraph-Static-Analysis
python tools/build.py
python tools/compare.py --case experiments/a1/Identities.java
```

The [build script](tools/build.py) exports a [pinned course revision](docs/upstream.md) into `build/handout/`, copies in the analyzer and invokes the bundled Gradle wrapper. The first build needs access to GitHub and Gradle dependencies. Rerun the build after changing Java sources under `src/`. The generated copy under `build/` is disposable.

[Identities.java](experiments/a1/Identities.java) starts with these assignments and queries.

```java
int a = args.length - 4;
int b = a + 7;
int c = 7 + a;
Benchmark.testSign(1, a - a);
Benchmark.testSign(2, b - c);
Benchmark.testSign(3, b - a);
```

The first three rows show how the answers change.

```text
Program | Query | Before | After | Change
a1-Identities | 1 | +-0 | 0 | narrower
a1-Identities | 2 | +-0 | 0 | narrower
a1-Identities | 3 | +-0 | + | narrower
```

`+-0` means that positive, negative and zero are all possible. The graph gives `a + 7` and `7 + a` the same equivalence class, so query 2 reduces to zero. In query 3, subtracting `a` leaves the constant 7, whose sign is `+`.

<details>
<summary>Run just the equality engine with a JDK</summary>

From the repository root, run the [standalone demo](src/test/java/pku/EGraphDemo.java). It needs no course checkout, Python or Gradle.

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/EGraphDemo.java
java -cp build/demo pku.EGraphDemo
```

Expect six `PASS` lines. The last check keeps `(a+a)/3` distinct from `a/3+a/3` because integer division truncates toward zero.

</details>

<details>
<summary>Use an existing checkout or build offline</summary>

Use `python tools/build.py --source ../sa-lab-handout` to read the pinned commit from a local Git checkout. The script leaves that checkout untouched. For a first offline build, add `--offline` and make sure the Gradle distribution and dependencies are cached. Once the framework has been exported, use `python tools/build.py --offline`.

</details>

## Verify relationships across control flow

### Loop invariants

In [Balance](experiments/loops/a1/Balance.java), the counters change in opposite directions. Their signs alone do not determine their sum.

```java
int n = args.length;
int a = 0, b = 0;
//@ invariant a + b == 0
for (int i = 1; i <= n; ++i) {
    a = a + 1;
    b = b - 1;
}
int c = a + b;
```

```sh
python tools/compare.py --loops verify --case experiments/loops/a1/Balance.java
```

The verifier checks the equality before the first iteration and on every backedge, including `continue`. The normal exit can then use `a == -b`, narrowing `c` from `+-0` to `0`. A `break` path keeps its own state. For bounded counters, `//@ invariant i in {0,1,2}` can keep iterations separate and improve points-to results.

Use `--loops verify` for checked annotations. **`--loops assume` trusts the supplied facts and can produce incorrect answers.** See the [loop guide](docs/loops.md) for supported guards and examples.

### Direct and mutual recursion

[Direct recursion](experiments/contracts/a2/DoubleRec.java) uses a precondition to justify the recursive call and a postcondition to describe the return value.

```java
//@ requires n >= 0
//@ ensures result == 2 * n
static int twice(int n) {
    if (n == 0) return 0;
    return twice(n - 1) + 2;
}
```

```sh
python tools/compare.py --contracts --case experiments/contracts/a2/DoubleRec.java
python tools/compare.py --contracts --case experiments/contracts/a2/MutualRec.java
```

The base case checks `0 == 2 * 0`. On the recursive path, `n >= 0` and `n != 0` justify `n - 1 >= 0`. The remaining goal is `2 * (n - 1) + 2 == 2 * n`. At a call from `main` with `n = args.length`, the analyzer can now prove `twice(n) - (n + n) == 0`.

For [mutual recursion](experiments/contracts/a2/MutualRec.java), the verifier checks the entire dependency group. A failed proof invalidates contracts that rely on it. Contracts describe **normal returns** under their preconditions. They establish partial correctness only. The worklist still handles reachability and heap effects. The verifier does not prove termination. See the [contract guide](docs/contracts.md).

### Read a diagnostic

| Status | Meaning |
| --- | --- |
| `VERIFIED` | The verifier discharged the proof obligations. Each call still needs to satisfy its preconditions. |
| `UNKNOWN` | A proof is blocked. The analyzer ignores that annotation and reports the first unresolved goal or reason. |
| `SKIPPED` | A call in `main` could not use a verified contract. The ordinary worklist result remains available. |

Changing the invariant in `Balance` to `a - b == 0` produces this diagnostic.

```text
INVARIANT 11 UNKNOWN preservation | candidate [a - b == 0] | goal b@head + 1 == b@head - 1 | reduced [0 == 2]
```

After one step the difference changes by 2. The diagnostic shows the symbolic obligation. The verifier does not search for concrete inputs or use an SMT solver.

## Measure precision

Each program is compiled once. Two JVMs run the same analyzer JAR. A query improves when the new set of possible signs or allocation labels is a **strict subset** of the old set. A wider or incomparable set counts as a regression. The course grader accepts ranges of answers, so two runs can have identical scores while one gives more precise results.

| Comparison | Programs | Queries | Narrower | Unchanged | Regressions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Public A1–A5 · enable e-graph | 75 | 258 | **20** | 238 | 0 |
| Public A1–A5 · add verified loops | 75 | 258 | **2** | 256 | 0 |
| Public A1–A5 · add verified contracts | 75 | 258 | 0 | 258 | 0 |
| Focused · enable e-graph | 8 | 42 | **35** | 7 | 0 |
| Focused · add verified loops | 6 | 8 | **7** | 1 | 0 |
| Focused · add verified contracts | 4 | 6 | **4** | 2 | 0 |

The **enable e-graph** rows compare this project's joint solver with the extension off and on. In the **add** rows both runs use the e-graph, and only the second uses annotations. The two public loop improvements come from `LoopAllocation`, where queries 2 and 3 shrink from `{1,2}` to `{2}`. Enabling both verifiers together gives the same two public improvements. The focused suites target specific rules and are reported separately. [Per-suite results and limitations](docs/evaluation.md)

Run the public comparisons from the repository root. The last command enables both verifiers together.

```sh
python tools/compare.py --report results/public.json
python tools/compare.py --loops verify --report results/loops-verify-public.json
python tools/compare.py --contracts --report results/contracts-public.json
python tools/compare.py --loops verify --contracts --jobs 4 --report results/combined-public.json
```

Run the three focused suites and the regression tests.

```sh
python tools/compare.py --extra --report results/extra.json
python tools/compare.py --loops verify --extra --report results/loops-verify.json
python tools/compare.py --contracts --extra --report results/contracts.json
```

```sh
python tools/test_loops.py
python tools/test_contracts.py
```

Use `--jobs 1` to reduce memory use. Each JSON report contains a summary and per-program `before` and `after` answers. The comparison exits with a nonzero status on a regression or a failed expected bound.

## Add a case

1. Copy an [example](experiments) and its matching `.out` file into a directory named `a1` through `a5` for the desired course profile. Keep the public class and file names aligned.
2. Give each `Benchmark.testSign` or `Benchmark.test` query a unique ID. Record the expected answer or allowed bounds in the `.out` file, one query per line, such as `1: 0`.
3. Run `python tools/compare.py --case path/to/a2/Example.java` with the desired verification flags. For external annotations, use `--loops verify --hints file.inv` or `--contracts --spec file.spec` with `--case`. The public experiments use [separate annotation files](experiments/hints) so the upstream tests stay intact.

## Read the code

| Entry point | Responsibility |
| --- | --- |
| [MySolver.java](src/main/java/pku/MySolver.java) | Follow `CombinedAnalysis.solve` → `step_joint` → `propagate`. The worklist tracks up to three recent call sites and joins signs, references and heap cells. |
| [IntEGraph.java](src/main/java/pku/IntEGraph.java) | Intern expressions, merge equivalent classes, rebuild parent nodes and compare bounded polynomial forms. |
| [LoopHint.java](src/main/java/pku/LoopHint.java) · [InvariantVerifier.java](src/main/java/pku/InvariantVerifier.java) | Locate loop headers, verify initiation and preservation, then supply exit equalities or finite counter partitions. |
| [FunctionContract.java](src/main/java/pku/FunctionContract.java) · [ContractVerifier.java](src/main/java/pku/ContractVerifier.java) | Bind parameters to entry values, check normal returns and track dependencies between contracts. |
| [Expr.java](src/main/java/pku/Expr.java) · [EGraphGuards.java](src/main/java/pku/EGraphGuards.java) | Parse annotation expressions and keep path-specific conditions local to a proof. |
| [compare.py](tools/compare.py) | Prepare inputs, run paired analyses, score answers and save reports. |

## Scope and credits

The analyzer targets the Lab A subset of Java. Loop verification handles simple loops in `main`. Contracts currently cover uniquely named `static int` methods with `int` parameters and one return equality. The verifier can return `UNKNOWN` for unsupported control flow or exhausted budgets. Polynomial coefficients wrap like Java `int`, while the underlying sign analysis has limited support for overflow on unknown operands. See the [architecture and limits](docs/architecture.md).

The design draws on Willsey et al., [*egg: Fast and Extensible Equality Saturation*](https://doi.org/10.1145/3434304) and the [egg implementation](https://github.com/egraphs-good/egg). The equality engine is written in Java. The repository contains the Lab A solver, extension and focused examples. The build obtains the course framework and grader separately. See [upstream sources and attribution](docs/upstream.md).
