# EGraph Static Analysis

[简体中文](README_zh.md) · [Quick start](#quick-start) · [Inference](#automatic-inference) · [Ghost variables](#handwritten-ghost-variables) · [Results](#measure-precision) · [Architecture](docs/architecture.md)

A Java 17 static analyzer that uses **equality graphs (e-graphs)** to improve sign and points-to analysis. It extends Lab A of [sa-lab-handout](https://github.com/Flying2019/sa-lab-handout) and analyzes [Tai-e](https://github.com/pascal-lab/Tai-e) intermediate representation.

A sign analysis can lose track of the fact that two expressions have the same value. For example, if `a` has unknown sign, what can we say about `(a + 7) - (7 + a)`? The e-graph puts the two sums in the same equivalence class. Their difference is **exactly zero**.

The analyzer carries these equalities across assignments, calls and heap reads. It can also **infer loop invariants and recursive function summaries**, or check handwritten annotations with the same equality engine. Proofs use no SMT solver.

On the [75 public A1–A5 programs](#measure-precision), the extended analyzer narrowed **22 of 258 query answers** relative to this project's baseline. Both scored 150/150.

## Quick start

Install Git, Python 3.10+ and JDK 17. Check that `java` and `javac` are on your `PATH`. Use `python3` if that is your Python command.

```sh
git clone https://github.com/LWLAymh/EGraph-Static-Analysis.git
cd EGraph-Static-Analysis
python tools/build.py
python tools/compare.py --case experiments/a1/Identities.java
```

The [build script](tools/build.py) exports a [pinned course revision](docs/upstream.md) into `build/handout/` and builds the analyzer with the bundled Gradle wrapper. The first build needs GitHub and Gradle dependency access. Edit Java files under `src/` and rebuild after changes. The files under `build/` are generated.

[Identities.java](experiments/a1/Identities.java) starts with `a = args.length - 4`, `b = a + 7` and `c = 7 + a`. All seven queries improve. Here are the first three.

| Query | Without e-graph | With e-graph | Reason |
| --- | --- | --- | --- |
| `a - a` | `+-0` | `0` | Both reads refer to the same value. |
| `b - c` | `+-0` | `0` | Addition is commutative. |
| `b - a` | `+-0` | `+` | The remaining constant is 7. |

`+-0` means positive, negative and zero are all possible. The analyzer reports a smaller set when it can rule out some possibilities.

<details>
<summary>Run just the equality engine with a JDK</summary>

From the repository root, run the [standalone demo](src/test/java/pku/EGraphDemo.java). It needs no course checkout, Python or Gradle.

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/EGraphDemo.java
java -cp build/demo pku.EGraphDemo
```

Expect six `PASS` lines. A saturation budget message can appear between them. The last check keeps `(a+a)/3` distinct from `a/3+a/3` because integer division truncates toward zero.

</details>

<details>
<summary>Use an existing checkout or build offline</summary>

Use `python tools/build.py --source ../sa-lab-handout` to read the pinned commit from a local Git checkout. The script leaves that checkout untouched. For a first offline build, add `--offline` and make sure the Gradle distribution and dependencies are cached. Once the framework has been exported, use `python tools/build.py --offline`.

</details>

## Automatic inference

[Compose.java](experiments/inference/a2/Compose.java) has no annotations. Its loop increments `a` and decrements `b`. Its recursive function `twice(n)` adds two per call until `n == 0`. Run both analyses together.

```sh
python tools/compare.py --loops infer --infer-contracts --case experiments/inference/a2/Compose.java
```

| Expression | Inferred fact | Before → After |
| --- | --- | --- |
| `balance = a + b` | `a + b == 0` holds at the loop header. | `+-0` → `0` |
| `error = twice(n) - 2*n` | `twice` returns `2*n` on normal return. | `+-0` → `0` |
| `balance + error` | Both results are zero. | `+-0` → `0` |

**Loops.** Each candidate gets a fresh e-graph. The verifier checks every entry path, then assumes only that candidate and checks every path back to the header, including `continue`. A `break` keeps its own exit state.

**Functions.** The verifier checks normal returns against the original arguments. A recursive call may use the candidate for the same function. In [MutualRec](experiments/contracts/a2/MutualRec.java), the verifier can inline one helper to reach the recursive call. It tries unconditional summaries first, then equality preconditions suggested by parameter comparisons. Callers must prove any precondition before using the summary.

Inference ignores the corresponding source annotations and external files. Search is bounded and may miss valid equations, especially when multiple loop candidates require joint induction. See [the walkthrough in Chinese](docs/inference.md) and [regression tests](tools/test_inference.py).

## Handwritten proofs

### Loop invariants

Add `//@ invariant a + b == 0` directly before a `while` or `for` loop, as in [Balance.java](experiments/loops/a1/Balance.java). The verifier checks all annotations on the same loop together. A finite set such as `//@ invariant i in {0,1,2}` can also keep different iterations separate for points-to analysis.

```sh
python tools/compare.py --loops verify --case experiments/loops/a1/Balance.java
```

### Handwritten ghost variables

[GhostSquares.java](experiments/ghosts/a1/GhostSquares.java) starts with `x = y = 0`. A ghost integer `k` counts completed iterations without changing the executable program.

```java
//@ ghost int k = 0
//@ update k = k + 1
//@ invariant x == 2 * k
//@ invariant y == k * k
while (n > 0) {
    y = y + x + 1;
    x += 2;
    n /= 2;
}
```

```sh
python tools/compare.py --loops verify --case experiments/ghosts/a1/GhostSquares.java
```

After one iteration, `x' = 2*k + 2` and `y' = k*k + 2*k + 1`. Both equations hold for `k' = k + 1`. At the normal exit, the analyzer can prove `x*x == 4*y` without knowing `k`. This rules out the branch that assigns `-1` and narrows the query to `+`.

Ghosts are **handwritten only**. Updates run in parallel on each backedge. Omit `update` for an entry snapshot. Ghosts always require verification. Use `--loops assume` with care, since it trusts ordinary annotations without ghosts. See the [loop guide](docs/loops.md#ghost-变量).

### Direct and mutual recursion

[Direct recursion](experiments/contracts/a2/DoubleRec.java) can use a return equality without any precondition.

```java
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

The base case checks `0 == 2 * 0`. On the recursive path, substitute the return equality for the inner call. The remaining goal is `2 * (n - 1) + 2 == 2 * n`. At a call from `main` with `n = args.length`, the analyzer can now prove `twice(n) - (n + n) == 0`.

Optional preconditions are **equalities only**, such as `//@ requires a == b` or `//@ requires a + 2 == 0`. The verifier assumes them locally in the method body. At each call it must first prove them for the actual arguments. In [Accumulator](experiments/contracts/a2/Accumulator.java), `n + acc == 0` is preserved because `(n - 1) + (acc + 1)` and `n + acc` share an e-class. An inequality makes the contract `UNKNOWN`.

For [mutual recursion](experiments/contracts/a2/MutualRec.java), the verifier checks the entire dependency group. A failed proof invalidates contracts that rely on it. Contracts describe **normal returns** under their preconditions. They establish partial correctness only. The worklist still handles reachability and heap effects. The verifier does not prove termination. See the [contract guide](docs/contracts.md).

### Read a diagnostic

| Status | Meaning |
| --- | --- |
| `INFERRED` | An automatically generated candidate passed verification. |
| `SATURATION_LIMIT` | Rewriting reached its budget. Proved equalities remain available. |
| `VERIFIED` | The verifier discharged the proof obligations. Each call still needs to satisfy its preconditions. |
| `UNKNOWN` | A proof is blocked. The analyzer ignores that annotation and reports the first unresolved goal or reason. |
| `SKIPPED` | A call in `main` could not use a verified contract. The ordinary worklist result remains available. |

With `--polynomial on`, changing the invariant in `Balance` to `a - b == 0` produces this diagnostic.

```text
INVARIANT 11 UNKNOWN preservation | candidate [a - b == 0] | goal b@head + 1 == b@head - 1 | reduced [0 == 2]
```

After one step the difference changes by 2. The diagnostic shows the symbolic obligation. The verifier does not search for concrete inputs or use an SMT solver.

## Choose the equality engine

| Option | How it proves equalities |
| --- | --- |
| `--polynomial off` (default) | Pure e-graph with explicit rules for associativity, distribution, factoring and negation. |
| `--polynomial on` | A polynomial index collects like terms and combines equations. It can cancel the odd factor in [`3*x == 3*y`](experiments/loops/a1/OddFactor.java) under Java `int` arithmetic. |
| `--polynomial compare` | Run the same analysis twice. **Before** uses pure rewriting. **After** uses polynomial optimization. |

Both engines use canonical operand ordering, congruence closure, constant folding and guarded division rules. Pure saturation defaults to 8 rounds per invocation, 384 generated nodes and 100,000 match attempts per graph. Tune these with `--saturation-rounds`, `--saturation-nodes` (0–512) and `--saturation-matches`. A cutoff preserves proved equalities. [How the engines work](docs/architecture.md)

## Measure precision

The comparison tool compiles each program once and runs two JVMs. An answer improves if the possible signs or allocation labels form a **strict subset** of the earlier answer. A wider or incomparable set counts as a regression. The course grader accepts ranges, so precision can improve even when both runs get full marks.

| Suite | Before → After | Queries | Narrower | Regressions |
| --- | --- | ---: | ---: | ---: |
| Public A1–A5 | Baseline → e-graph with polynomial optimization | 258 | 20 | 0 |
| Public A1–A5 | Pure e-graph → add automatic inference | 258 | 2 | 0 |
| Public A1–A5 | Baseline → pure e-graph with automatic inference | 258 | **22** | 0 |
| 15 loop and function examples | Pure e-graph → add automatic inference | 19 | **16** | 0 |
| 23 focused examples | Pure → polynomial, with matching verification settings | 61 | 10 | 0 |

The baseline is this project's joint solver with the e-graph disabled. The 22-query result compares the baseline and final answers directly. In `LoopAllocation`, inference discovers `i in {0,1,2}`. Queries 2 and 3 both shrink from `{1,2}` to `{2}`. The focused suites overlap and should be read separately. [Measurements and reproduction details](docs/evaluation.md) · [Inference results](docs/inference.md#实测结果)

The first two commands below save the baseline under `public.json` → `before` and the final answers under `auto-public.json` → `after`. The third command runs the 15 focused programs. With `--polynomial compare`, the last command isolates the effect of polynomial optimization on verified loops.

```sh
python tools/compare.py --polynomial on --report results/public.json
python tools/compare.py --loops infer --infer-contracts --report results/auto-public.json
python tools/compare.py --loops infer --infer-contracts --extra --report results/auto-extra.json
python tools/compare.py --polynomial compare --loops verify --extra --report results/poly-loops.json
```

Run the regression tests for loops, contracts, inference and ghosts.

```sh
python tools/test_loops.py
python tools/test_contracts.py
python tools/test_inference.py
python tools/test_ghosts.py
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
| [IntEGraph.java](src/main/java/pku/IntEGraph.java) | Intern expressions, merge equivalent classes, rebuild parent nodes and run bounded rewrites or polynomial normalization. |
| [LoopHint.java](src/main/java/pku/LoopHint.java) · [InvariantVerifier.java](src/main/java/pku/InvariantVerifier.java) | Locate loop headers, verify initiation and preservation, then supply exit equalities or finite counter partitions. |
| [FunctionContract.java](src/main/java/pku/FunctionContract.java) · [ContractVerifier.java](src/main/java/pku/ContractVerifier.java) | Bind parameters to entry values, check normal returns and track dependencies between contracts. |
| [LoopInference.java](src/main/java/pku/LoopInference.java) | Generate loop candidates from the IR and check each independently. |
| [ContractInference.java](src/main/java/pku/ContractInference.java) | Propose return expressions and equality preconditions for verification. |
| [CandidateTerms.java](src/main/java/pku/CandidateTerms.java) | Recover arithmetic expressions from straight-line IR for both inference passes. |
| [GhostVariables.java](src/main/java/pku/GhostVariables.java) | Parse proof variables, initialize them, update them in parallel and hide their exit bindings. |
| [Expr.java](src/main/java/pku/Expr.java) | Parse the integer expressions shared by loop invariants and function contracts. |
| [compare.py](tools/compare.py) | Prepare inputs, run paired analyses, score answers and save reports. |

## Scope and credits

The analyzer targets the Lab A subset of Java. Loop verification handles simple loops in `main`. Contracts currently cover uniquely named `static int` methods with `int` parameters and one return equality. The verifier can return `UNKNOWN` for unsupported control flow or exhausted budgets. Polynomial coefficients wrap like Java `int`, while the underlying sign analysis has limited support for overflow on unknown operands. See the [architecture and limits](docs/architecture.md).

The design draws on Willsey et al., [*egg: Fast and Extensible Equality Saturation*](https://doi.org/10.1145/3434304) and the [egg implementation](https://github.com/egraphs-good/egg). The equality engine is written in Java. The repository contains the Lab A solver, extension and focused examples. The build obtains the course framework and grader separately. See [upstream sources and attribution](docs/upstream.md).
