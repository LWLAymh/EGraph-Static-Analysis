# Precision measurements

[Overview](../README.md) · [Implementation](architecture.md) · [Run the comparison](../tools/compare.py)

Measured locally on Windows with JDK 17 and Python 3.12 using the [pinned framework](upstream.md). The following baseline measurements use `--polynomial on --overflow`. The default now uses mathematical integers. In `AlgebraGuards` query 5, the expression is 2³² times the input variable over mathematical integers and zero with Java wraparound. The latter run uses `AlgebraGuards.overflow.out`. Each program is compiled once. Two separate JVMs run the same analyzer JAR with the E-graph extension disabled and enabled. The baseline is this project's joint solver with `-Dpku.egraph=false`. The upstream template solver is a separate implementation.

A query improves if the enabled answer is a strict subset of the baseline answer and satisfies its expected bounds. The tool counts a wider or incomparable set as a regression. It checks all enabled answers against the course scorer and exits with a nonzero status on a failed case or regression. Sign strings encode possible signs, e.g. `+-0` allows positive, negative and zero. Points-to answers are sets of allocation labels.

## Public programs

| Suite | Programs | Queries | Improved | Unchanged | Regressions |
| --- | ---: | ---: | ---: | ---: | ---: |
| A1 · intraprocedural signs | 15 | 52 | 4 | 48 | 0 |
| A2 · interprocedural signs | 15 | 41 | 0 | 41 | 0 |
| A3 · intraprocedural pointers | 15 | 58 | 0 | 58 | 0 |
| A4 · context-sensitive pointers | 15 | 52 | 0 | 52 | 0 |
| A5 · joint signs and pointers | 15 | 55 | 0 | 55 | 0 |
| **Total** | **75** | **258** | **4** | **254** | **0** |

Both sides scored 150/150. The baseline includes the same signed intervals, constant arithmetic and bounded loop partitions as the enabled analysis. These can settle queries independently, including `a % -1` in [Identities](../experiments/a1/Identities.java). The numbers above supersede the comparison against the older sign domain at commit `aa6661e`. Hidden A5 cases are excluded.

### Automatic inference

Comparing the same baseline directly with pure e-graph analysis plus [automatic inference](inference.md) gives **5 narrower answers, 253 unchanged and 0 regressions**. Relative to the pure e-graph alone, automatic inference improves 1 answer. In `a3-LoopAllocation`, an inferred finite counter separates heap allocations at the same program point. Query 2 narrows from `1 2` to `2`.

## Focused examples

| Example | Improved / total | Purpose |
| --- | ---: | --- |
| [Algebra](../experiments/a1/Algebra.java) | 12 / 12 | Distribution, associativity, common factors and quotient identities |
| [AlgebraGuards](../experiments/a1/AlgebraGuards.java) | 2 / 6 | Overflow, nonzero guards and counterexamples |
| [BranchFacts](../experiments/a1/BranchFacts.java) | 1 / 4 | Branch-local equalities |
| [DivGuard](../experiments/a1/DivGuard.java) | 2 / 4 | Guarded division and remainder |
| [Identities](../experiments/a1/Identities.java) | 6 / 7 | Equivalent expressions and cancellation |
| [Versions](../experiments/a1/Versions.java) | 2 / 3 | Assignments and loop iterations |
| [AcrossCalls](../experiments/a2/AcrossCalls.java) | 3 / 3 | Arguments and return values |
| [HeapValues](../experiments/a5/HeapValues.java) | 3 / 3 | Aliases, field snapshots and array accesses |
| **Total** | **31 / 42** | **11 unchanged, 0 regressions** |

These examples deliberately exercise the implemented rules. Each program has an adjacent `.out` file with the expected answer or acceptable bounds. They are reported separately from the public benchmarks.

## Loop and function examples

With the pure e-graph enabled on both sides, [automatic inference](inference.md) narrows 16 of 19 queries on the combined set of 11 loop and 4 contract examples. The other 3 stay unchanged. The scores are 17/30 and 30/30. The [handwritten loop](loops.md) and [function contract](contracts.md) guides also document earlier experiments with manual annotations.

## Reproduce

After [building the analyzer](../README.md#quick-start), run the following commands from the repository root.

```sh
python tools/compare.py --overflow --polynomial on --report results/public.json
python tools/compare.py --overflow --polynomial on --extra --report results/extra.json
python tools/compare.py --overflow --loops infer --infer-contracts --report results/auto-public.json
python tools/compare.py --overflow --loops infer --infer-contracts --extra --report results/auto-extra.json
```

For the direct comparison, use `public.json` → `before` and `auto-public.json` → `after` from the same build. The automatic report alone measures the incremental effect of inference on the pure e-graph. The focused suites have separate oracles and should be read independently.

The build manifest records the framework revision, source digests and JAR digest. Reports include this manifest, Git revision and dirty flag, budgets, input hashes and paired answers. `failed_before` and `failed_after` count programs outside the expected bounds. A narrower answer outside the bounds counts as `invalid_narrower` and fails the comparison. Baseline failures alone are allowed because some focused tests require a proof to meet the target. Use `--jobs 1` to reduce memory use.

## Pure saturation versus polynomial optimization

On the current revision, `python tools/compare.py --overflow --polynomial compare --loops verify --extra` narrows 2 of 13 queries with the same handwritten annotations on both sides. `OddFactor` and `Offsets` reach zero. The other 11 queries stay unchanged.

### Earlier comparison

`--polynomial compare` keeps the E-graph enabled on both sides and applies the same annotations to each. **Before** uses bounded rewriting. **After** uses the polynomial index. The following table records the earlier comparison at commit `aa6661e`, before incremental saturation and the new integer domain. Run the commands below to measure the current revision.

| Suite | Programs | Queries | Narrower with optimization | Unchanged | Regressions | Programs reaching a pure-mode limit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Public A1–A5 with both verifiers | 75 | 258 | 0 | 258 | 0 | 1 |
| Expression and heap examples | 8 | 42 | 8 | 34 | 0 | 2 |
| Loop examples | 11 | 13 | 2 | 11 | 0 | 2 |
| Contract examples | 4 | 6 | 0 | 6 | 0 | 3 |

Both engines scored 150/150 on the public programs. The narrower answers were in `Algebra` (5–9, 11, 12), `AlgebraGuards` (5), `OddFactor` (1) and `Offsets` (1). The `OddFactor` result uses cancellation of an odd coefficient. In `Algebra`, earlier rewrites compete with later queries for a shared budget. Adding rules can therefore reduce precision on later queries. A cutoff does not establish that an equality is false.

```sh
python tools/compare.py --overflow --polynomial compare --loops verify --contracts --jobs 4 --report results/poly-public.json
python tools/compare.py --overflow --polynomial compare --extra --jobs 4 --report results/poly-extra.json
python tools/compare.py --overflow --polynomial compare --loops verify --extra --jobs 4 --report results/poly-loops.json
python tools/compare.py --overflow --polynomial compare --contracts --extra --jobs 3 --report results/poly-contracts.json
```

Each report includes per-program `seconds` and `limits` for both configurations. Time includes JVM startup and framework work. Summing elapsed times across concurrently running JVMs counts overlapping intervals more than once. These totals do not isolate rewrite cost. The course scorer checks **After** for the exit status. Some focused examples require the polynomial engine to meet their expected bounds, so a standalone pure-mode run can exit with a failed precision check.
