# EGraph Static Analysis

[中文](README_zh.md) · [How it works](docs/architecture.md) · [Results](docs/evaluation.md) · [Examples](experiments)

A Java 17 static analyzer that uses **equality graphs (e-graphs)** to improve integer sign analysis and refine points-to sets in Tai-e. It extends a context-sensitive worklist solver developed for Lab A of [sa-lab-handout](https://github.com/Flying2019/sa-lab-handout).

## Why keep equalities?

Consider this fragment from [Identities.java](experiments/a1/Identities.java).

```java
int a = args.length - 4;
int b = a + 7;
int c = 7 + a;
```

A sign analysis can lose the connection between two reads of the same value. The e-graph remembers that `b` and `c` belong to one equivalence class. That makes the difference exactly zero even when the sign of `a` is unknown.

| Query | Sign analysis | With e-graph |
| --- | --- | --- |
| `a - a` | Negative, zero or positive | Zero |
| `b - c` | Negative, zero or positive | Zero |
| `b - a` | Negative, zero or positive | Positive |

## Try it with just a JDK

Run from the project root with JDK 17. The [demo](src/test/java/pku/EGraphDemo.java) checks five equalities and one counterexample involving integer division. It has no external dependencies.

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/EGraphDemo.java
java -cp build/demo pku.EGraphDemo
```

## Measure precision

The full experiment requires Git, Python 3.10+ and JDK 17. The [build script](tools/build.py) fetches the [pinned course framework](https://github.com/Flying2019/sa-lab-handout/tree/701310fe946ce4816132a924f26eed3f10f8fa52) into `build/`, integrates the solver and runs the Gradle wrapper. The first build needs access to GitHub and Gradle dependencies. Use `python3` if your system has no `python` command.

```sh
python tools/build.py
python tools/compare.py --extra --report results/extra.json
python tools/compare.py --report results/public.json
```

If you already have the course Git checkout, replace the first command with `python tools/build.py --source ../sa-lab-handout`. With a cached Gradle distribution and dependencies, add `--offline`. The build reads the pinned commit and leaves the checkout untouched. Rerun the build after editing either Java source file.

| Suite | Programs | Queries | Strictly narrower | Unchanged | Regressions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Public A1–A5 | 75 | 258 | **20** | 238 | 0 |
| Focused examples | 8 | 42 | **35** | 7 | 0 |

Both modes scored **150/150** on the public programs. The grader accepts a range of answers, so we compare the actual sets returned at each query. The focused examples target specific rewrites and are reported separately. See [measurements and limitations](docs/evaluation.md).

## What changed

- [IntEGraph.java](src/main/java/pku/IntEGraph.java) maintains equivalence classes with union-find, hash-consing and rebuilding. Bounded polynomial normalization recognizes equivalent sums and products under Java `int` arithmetic.
- [MySolver.java](src/main/java/pku/MySolver.java) carries these equalities through local assignments, calls and heap accesses. At control-flow joins it keeps only equalities supported by all incoming states.
- [compare.py](tools/compare.py) runs the same analyzer twice with `-Dpku.egraph=false` and `-Dpku.egraph=true`. Both runs use the same compiled input.

## Scope and credits

This repository contains the analysis extension, its Lab A solver and focused examples. Course materials, the grader, Tai-e and Lab B solutions are excluded. The integration uses the course distribution of [Tai-e](https://github.com/pascal-lab/Tai-e). The design draws on Willsey et al., [*egg: Fast and Extensible Equality Saturation*](https://doi.org/10.1145/3434304) and the [egg implementation](https://github.com/egraphs-good/egg). The Java implementation has no Rust dependency.

See [upstream sources and attribution](docs/upstream.md).
