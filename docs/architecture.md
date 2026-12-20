# How the analysis works

[Overview](../README.md) · [Evaluation](evaluation.md) · [中文说明](../README_zh.md)

```mermaid
flowchart TD
    A[Tai-e IR] --> B[Context-sensitive worklist]
    B --> C[Statement transfer]
    C --> D[Integer signs and expression handles]
    C --> E[Points-to sets and heap cells]
    D <--> F[E-graph and polynomial normalization]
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

[This implementation](../src/main/java/pku/IntEGraph.java) uses a single graph per analysis. `intern` indexes each operator and its canonical child classes. `union` merges classes and favors constant representatives. After a merge, `rebuild` rescans nodes, repairs keys and merges equivalent parents until no more merges occur.

| Pattern | Example | Mechanism |
| --- | --- | --- |
| Commutativity | `a+b = b+a` | Order the operands of addition and multiplication |
| Cancellation | `(a+b)-a = b` | Inspect equivalent child forms |
| Associativity and distribution | `a*(b+c) = a*b+a*c` | Compare sparse polynomial forms |
| Collecting terms | `3*a+2*a = 5*a` | Add coefficients of matching monomials |
| Integer division | `(a/b)*b+a%b = a` | Match dividend and divisor when the divisor is known nonzero |

A polynomial maps a sorted list of factors to an integer coefficient. Both factored and expanded expressions keep their original nodes. The polynomial acts as a second index for equivalent nodes. Coefficient arithmetic wraps like Java `int`. Division and remainder are opaque to polynomial normalization. In particular, integer division cannot generally be distributed over addition.

### 3. Separate branch facts from identities

On the true edge of `a == 2`, the current binding can temporarily refer to the constant 2. `narrowedFrom` retains the incoming expression as an additional proof. `JointValue.join` unions possible signs and references but retains only expressions justified on every incoming path. A branch fact never changes equality globally. See [AlgebraGuards](../experiments/a1/AlgebraGuards.java).

If a loop loses the expression for `x`, a single instruction reading `x` twice still reads the same value. A temporary placeholder allows `x-x` to fold to zero. Only a constant can escape this use of the placeholder.

## Limits

- The graph admits 1,024 binary nodes. New expressions beyond that budget use ordinary sign transfer. Polynomials admit up to 32 terms and 12 factors per term. Exceeding either limit treats the whole subexpression as an atom.
- Rebuilding scans the small graph. The implementation does not enumerate all rewrites or extract an optimal expression.
- A join can lose relational information. The sign transfer functions inherited from the baseline have limited support for overflow on unknown operands. The reported checks are empirical and do not prove soundness for arbitrary Java programs.
