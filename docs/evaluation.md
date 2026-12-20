# Precision measurements

[Overview](../README.md) · [Implementation](architecture.md) · [Run the comparison](../tools/compare.py)

Measured locally on Windows with JDK 17 and Python 3.12 using the [pinned framework](upstream.md). The following baseline measurements use `--polynomial on`. Each program is compiled once. Two separate JVMs run the same analyzer JAR with the E-graph extension disabled and enabled. The baseline is this project's joint solver with `-Dpku.egraph=false`. The upstream template solver is a separate implementation.

A query improves if the enabled answer is a strict subset of the baseline answer. The tool counts a wider or incomparable set as a regression. It checks all enabled answers against the course scorer and exits with a nonzero status on a failed case or regression. Sign strings encode possible signs, e.g. `+-0` allows positive, negative and zero. Points-to answers are sets of allocation labels.

## Public programs

| Suite | Programs | Queries | Improved | Unchanged | Regressions |
| --- | ---: | ---: | ---: | ---: | ---: |
| A1 · intraprocedural signs | 15 | 52 | 17 | 35 | 0 |
| A2 · interprocedural signs | 15 | 41 | 0 | 41 | 0 |
| A3 · intraprocedural pointers | 15 | 58 | 0 | 58 | 0 |
| A4 · context-sensitive pointers | 15 | 52 | 0 | 52 | 0 |
| A5 · combined analysis | 15 | 55 | 3 | 52 | 0 |
| **Total** | **75** | **258** | **20** | **238** | **0** |

Both modes achieved 150/150. The 20 narrower answers occur in 11 programs. Repeated reads after loops explain the gains in `LoopBreak`, `LoopContinue`, `NestedControl` and `NestedControlNegative`. In `BranchNegative`, constant-aware comparison removes an infeasible return path and narrows a points-to set from two objects to one.

The `pku.egraph` switch controls the whole extension, including constant folding and branch refinement. The full gain cannot be attributed solely to polynomial rewriting. The public suite excludes hidden A5 tests.

## Focused examples

| Example | Improved / total | Purpose |
| --- | ---: | --- |
| [Algebra](../experiments/a1/Algebra.java) | 12 / 12 | Distribution, associativity, common factors and quotient identities |
| [AlgebraGuards](../experiments/a1/AlgebraGuards.java) | 2 / 6 | Overflow, nonzero guards and counterexamples |
| [BranchFacts](../experiments/a1/BranchFacts.java) | 2 / 4 | Branch-local equalities |
| [DivGuard](../experiments/a1/DivGuard.java) | 4 / 4 | Guarded division and remainder |
| [Identities](../experiments/a1/Identities.java) | 7 / 7 | Equivalent expressions and cancellation |
| [Versions](../experiments/a1/Versions.java) | 2 / 3 | Assignments and loop iterations |
| [AcrossCalls](../experiments/a2/AcrossCalls.java) | 3 / 3 | Arguments and return values |
| [HeapValues](../experiments/a5/HeapValues.java) | 3 / 3 | Aliases, field snapshots and array accesses |
| **Total** | **35 / 42** | **7 unchanged, 0 regressions** |

These examples deliberately exercise the implemented rules. Each program has an adjacent `.out` file with the expected answer or acceptable bounds. They are reported separately from the public benchmarks.

## Incremental annotation experiments

The [loop experiment](loops.md) keeps the e-graph enabled in both runs and compares the effect of optional annotations. Its 2 additional public improvements and 12 focused improvements are reported separately from the tables above.

The [contract experiment](contracts.md) verified 12 declarations across 5 public programs. The public answers stayed the same. On the [focused contract examples](../experiments/contracts/a2), 4 of 6 queries narrowed. The other 2 check how the analyzer handles calls inside and outside a precondition.

With both verifiers enabled, the analyzer checked 6 loop annotations and 12 function contracts. Relative to the unannotated e-graph it narrowed only queries 2 and 3 of `a3-LoopAllocation`, both from `{1,2}` to `{2}`. Comparing the combined answers against the original solver with the e-graph disabled gives **22 narrower queries, 236 unchanged and 0 regressions**. Both scored 150/150.

## Reproduce

After [building the analyzer](../README.md#quick-start), run these commands from the repository root.

```sh
python tools/compare.py --polynomial on --report results/public.json
python tools/compare.py --polynomial on --extra --report results/extra.json
python tools/compare.py --polynomial on --loops verify --contracts --jobs 4 --report results/combined-public.json
```

Compare `public.json` → `before` against `combined-public.json` → `after` for the full extension. The combined report alone measures the incremental effect of annotations on the e-graph.

Each report contains a `summary` and paired `before` and `after` dictionaries keyed by program. Each program records its score and raw answers by query ID. Use `--jobs 1` for serial execution on machines with limited memory.

## Pure saturation versus polynomial optimization

`--polynomial compare` keeps the E-graph enabled on both sides and applies the same annotations to each. **Before** uses bounded rewriting. **After** uses the polynomial index. These measurements use the default saturation budgets in [the implementation notes](architecture.md).

| Suite | Programs | Queries | Narrower with optimization | Unchanged | Regressions | Programs reaching a pure-mode limit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Public A1–A5 with both verifiers | 75 | 258 | 0 | 258 | 0 | 1 |
| Expression and heap examples | 8 | 42 | 8 | 34 | 0 | 2 |
| Loop examples | 11 | 13 | 2 | 11 | 0 | 2 |
| Contract examples | 4 | 6 | 0 | 6 | 0 | 3 |

Both engines scored 150/150 on the public programs. The narrower answers were in `Algebra` (5–9, 11, 12), `AlgebraGuards` (5), `OddFactor` (1) and `Offsets` (1). The `OddFactor` result uses cancellation of an odd coefficient. In `Algebra`, earlier rewrites compete with later queries for a shared budget. Adding rules can therefore reduce precision on later queries. A cutoff does not establish that an equality is false.

```sh
python tools/compare.py --polynomial compare --loops verify --contracts --jobs 4 --report results/poly-public.json
python tools/compare.py --polynomial compare --extra --jobs 4 --report results/poly-extra.json
python tools/compare.py --polynomial compare --loops verify --extra --jobs 4 --report results/poly-loops.json
python tools/compare.py --polynomial compare --contracts --extra --jobs 3 --report results/poly-contracts.json
```

Each report includes per-program `seconds` and `limits` for both configurations. Time includes JVM startup and framework work. Summing elapsed times across concurrently running JVMs counts overlapping intervals more than once. These totals do not isolate rewrite cost. The course scorer checks **After** for the exit status. Some focused examples require the polynomial engine to meet their expected bounds, so a standalone pure-mode run can exit with a failed precision check.
