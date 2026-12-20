# How the analysis works

[Overview](../README.md) · [Evaluation](evaluation.md) · [中文说明](../README_zh.md)

```mermaid
flowchart TD
    A[Tai-e IR] --> B[Context-sensitive worklist]
    B --> C[Statement transfer]
    C --> D[Integer signs and expression handles]
    C --> E[Points-to sets and heap cells]
    D <--> F[E-graph with rewrites or polynomial normalization]
    D --> G[Branch refinement]
    E --> G
    G --> H[Join at each successor]
    H -->|State changed| B
    B -->|Fixed point| I[Collect query results]
```

## Walk through a query

Take [Identities](../experiments/a1/Identities.java). The analyzer binds the length of the entry array to a symbolic value and represents `a = args.length - 4` as a subtraction. Since `b = a + 7` and `c = 7 + a` have the same canonical operands, the graph returns the same handle for both. The rewrite for `SUB(t, t)` unifies the difference with the constant zero. The sign domain can then answer the query without knowing the input length.

### 1. Track values across statements

In [MySolver.java](../src/main/java/pku/MySolver.java), `CombinedAnalysis.solve` starts at the entry method. The worklist keys each instruction by method, up to three recent call sites and statement index. `step_joint` dispatches branches, calls and returns. `transfer_joint` handles ordinary assignments and heap operations.

Each `JointValue` holds a sign bit set, possible heap references, nullability and optional expression handles. Assignment updates the destination binding. It never makes the old and new values globally equal. A field read captures the current value, so later writes cannot change that snapshot. See [HeapValues](../experiments/a5/HeapValues.java).

### 2. Discover equalities

[This implementation](../src/main/java/pku/IntEGraph.java) uses a shared graph for the worklist. Annotation verifiers build separate graphs so that a hypothesis cannot change the worklist's equivalence classes. `intern` indexes each operator and its canonical child classes. `union` merges classes and favors constant representatives. After a merge, `rebuild` rescans nodes, repairs keys and merges equivalent parents until no more merges occur.

| Pattern | Example | Mechanism |
| --- | --- | --- |
| Commutativity | `a+b = b+a` | Order the operands of addition and multiplication |
| Cancellation | `(a+b)-a = b` | Inspect equivalent child forms |
| Associativity and distribution | `a*(b+c) = a*b+a*c` | Explicit rewrites or sparse polynomial forms |
| Collecting terms | `3*a+2*a = 5*a` | Factor and fold constants, or sum coefficients directly |
| Integer division | `(a/b)*b+a%b = a` | Match dividend and divisor when the divisor is known nonzero |

### How pure saturation works

For a direct JVM run, put system properties before `-jar`. The default is `-Dpku.egraph=true -Dpku.polynomial=false`. To tune expansion, use `-Dpku.saturation.rounds=8`, `-Dpku.saturation.nodes=384` and `-Dpku.saturation.matches=100000`. Set `-Dpku.polynomial=true` for the polynomial index or `-Dpku.egraph=false` for the baseline.

The default path in `IntEGraph` bypasses polynomial construction, indexing, rule learning and reduction, including in proof diagnostics. An inserted term or merged assumption starts `Saturation.run`. Each round scans the nodes present at its start, matches member expressions in the child classes, interns right-hand sides, then applies the pending unions and rebuilds. It stops when no new nodes or merges appear. For example, from `a*(b+c)` the graph can add `a*b+a*c`. The reverse rule can factor out a common operand. The matcher skips constant classes and immediate self-loops to avoid repeatedly inserting identities.

Each invocation gets eight rounds. The next input can start another invocation. Each graph gets 384 generated binary nodes and 100,000 match attempts across invocations. Forks inherit the remaining budget. Hitting either graph limit disables further expansion while the ordinary graph still accepts input terms, folds constants and maintains congruence within its overall size limit. The first cutoff logs `SATURATION_LIMIT` with the reason and counters. No fallback to polynomial reasoning occurs.

With `--polynomial on`, the same graph uses a bounded polynomial index in place of the expanding rewrite loop. The two paths can prove different identities. In particular, merging `3*x` and `3*y` alone does not merge `x` and `y` by congruence. The polynomial engine can cancel that odd coefficient under Java integer wraparound.

A polynomial maps a sorted list of factors to an integer coefficient. Both factored and expanded expressions keep their original nodes. The polynomial acts as a second index for equivalent nodes. Coefficient arithmetic wraps like Java `int`. Division and remainder are opaque to polynomial normalization. In particular, integer division cannot generally be distributed over addition.

### 3. Separate branch facts from identities

On the true edge of `a == 2`, the current binding can temporarily refer to the constant 2. `narrowedFrom` retains the incoming expression as an additional proof. `JointValue.join` unions possible signs and references but retains only expressions justified on every incoming path. A branch fact never changes equality globally. See [AlgebraGuards](../experiments/a1/AlgebraGuards.java).

If a loop loses the expression for `x`, a single instruction reading `x` twice still reads the same value. A temporary placeholder allows `x-x` to fold to zero. Only a constant can escape this use of the placeholder.

### 4. Verify optional annotations

[Loop invariants](loops.md) are checked on entry and on backedges. An invariant can equate two polynomial expressions. For example, [HiddenSteps](../experiments/loops/a1/HiddenSteps.java) equates `x*x` and `4*y`. The verifier merges the two terms in the induction step. It also records their polynomial difference as zero so that a larger expanded expression such as `x*x + 4*x + 4` can match `4*y + 4*x + 4`. [Scaling](../experiments/loops/a1/Scaling.java) illustrates multiplication by a symbolic factor. The reducer matches a leading monomial inside a larger one, respecting factor multiplicities and Java integer wraparound. It subtracts the corresponding monomial multiple of the known zero polynomial and stops after 32 replacements. For example, it can subtract `n⁶*(area³ - volume²)` from `area³*n⁶` even when `n` might be zero. Cancelling a common even factor across an equality would be unsound for Java integers.

After verification, the worklist can bind related values on the normal exit or partition loop states by a finite counter. Only fresh symbols for that loop carry the verified identities on its normal exit. A break can leave the loop before a relation has been restored, so its state bypasses the normal exit binding.

[Function contracts](contracts.md) refer to parameter values at method entry. Each precondition equates two integer expressions. The verifier merges them only in the method's proof graph. When a branch introduces an equality, the verifier forks the graph so the merge stays local to that path. It retains both successors of an undecided order comparison without inferring bounds. At a call site, it checks that each pair of instantiated expressions already shares an e-class before using the return equality. It records proof dependencies and propagates a failed proof to its callers, including callers in the same recursive cycle. At analysis time, `call_joint` waits for a normal exit and transfers heap effects before using a verified equality for the return value. The verifier establishes partial correctness only.

### 5. Combine polynomial equalities with optimization enabled

Congruence closure already combines equalities between represented terms. If `x*y == a` and `x*z == b`, the terms `a*z` and `b*y` need a common equivalent expression. The intermediate product `x*y*z` may be absent. The polynomial engine handles this case by comparing overlapping leading monomials. Subtracting `y*(x*z-b)` from `z*(x*y-a)` cancels `x*y*z` and yields a new zero polynomial `b*y-a*z`. This works for zero and nonzero `x`.

`IntEGraph.learn` queues the derived relation and checks it against earlier rules. `reindexPolynomials` merges previously created terms with the same reduced form, then `rebuild` propagates those equalities to parent nodes. The same machinery runs in contract proof graphs and on fresh symbols for verified loop exits.

Coefficients are Java `int` values modulo 2³². Each nonzero leading coefficient factors into an odd unit and a power of two. Only the odd part is invertible. For a remaining factor 2ᵏ, reduction leaves the low k bits of the coefficient. Multiplying the rule by 2³²⁻ᵏ can eliminate its leading term and expose another constraint. These operations never divide by a variable.

Run the [standalone checks](../src/test/java/pku/PolynomialChecks.java) with JDK 17.

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/PolynomialChecks.java src/test/java/pku/SaturationChecks.java
java -cp build/demo pku.SaturationChecks
java -cp build/demo pku.PolynomialChecks
```

## Limits

- With polynomial optimization, the verifier keeps up to 64 polynomial rules and examines at most 256 rule pairs. Each polynomial reduction stops after 32 substitutions. Incomplete reduction can leave valid equalities unproved.

- The graph admits 1,024 binary nodes. New expressions beyond that budget use ordinary sign transfer. Polynomials admit up to 32 terms and 12 factors per term. Exceeding either limit treats the whole subexpression as an atom.
- Rebuilding scans the small graph. Saturation is bounded and does not extract an optimal expression.
- A join can lose relational information. The sign transfer functions inherited from the baseline have limited support for overflow on unknown operands. The reported checks are empirical and do not prove soundness for arbitrary Java programs.
