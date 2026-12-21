# How the analysis works

[Overview](../README.md) · [Evaluation](evaluation.md) · [中文说明](../README_zh.md)

```mermaid
flowchart TD
    A[Tai-e IR] --> B[Context-sensitive worklist]
    B --> C[Statement transfer]
    C --> D[Signs, integer ranges and expression handles]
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

In [MySolver.java](../src/main/java/pku/MySolver.java), `CombinedAnalysis.solve` starts at the entry method. A worklist key includes the method, up to three recent call sites, the active loop partitions and the instruction index. `step_joint` dispatches branches, calls and returns. `transfer_joint` handles ordinary assignments and heap operations.

A `JointValue` combines a sign mask, a signed integer interval, possible heap references, nullability and optional expression handles. Assignment replaces the destination binding. A field read captures the current value, so later writes cannot change that snapshot. See [HeapValues](../experiments/a5/HeapValues.java).

#### Integer ranges and wraparound

[IntRange.java](../src/main/java/pku/IntRange.java) tracks a closed interval alongside the sign mask, including when the e-graph is disabled. The mask can exclude zero even if the interval crosses zero. `number` intersects the two descriptions, and a singleton interval supplies a constant. A join widens growing bounds using a finite set of thresholds. This lets a loop such as `i++` reach a fixed point without visiting every integer.

By default integer arithmetic does not wrap. `IntRange` widens very large endpoints toward infinity. It preserves the sign of a square even when the operands span both signs. E-graph constants and polynomial coefficients use `BigInteger` up to a 4096-bit budget. Larger expressions can remain symbolic. Division truncates toward zero.

With `--overflow` (`-Dpku.overflow=true`), `compute` uses Java `int` arithmetic for singletons. For wider operands, interval operations use `long` endpoints to detect possible overflow. For example, `46341 * 46341` is negative as a Java `int`. When overflow is possible, the transfer allows every sign and the full integer range. An independent equality proof can still recover a constant. Negation uses subtraction from zero, and division accounts for `Integer.MIN_VALUE / -1`. The analyzer only builds division and remainder terms when it can exclude a zero divisor.

A narrowing cast to `byte`, `short` or `char` retains the incoming expression when its range fits. Otherwise an exact value is converted using Java's cast semantics. A nonconstant that may lose high bits gets the target type's range and loses the old expression.

#### Small loops

When both operands of a loop guard in `main` are within `[-8,8]`, the worklist can track the first eight visits separately at up to two nested headers. This preserves the link between `i < 4` and a second variable incremented alongside `i`. The last partition accepts every later backedge and still runs to a fixed point. Leaving the loop drops the visit count. The baseline also uses this bound. A verified finite counter uses the existing value partition instead, which also distinguishes heap allocations.

#### Entry arguments and arrays

The entry state gives `args` a non-null array object. Reading its length through an alias returns the same input expression. The string elements can be null and share an abstract string object. String and class literals are non-null. `instanceof` combines the results for all possible receiver types, with null contributing false.

`Arrays.fill` handles both the whole array and a half-open range. A definite write to a unique array can replace a whole abstract cell. A partial write to the cell for positive indices preserves untouched values. Sorting joins the possible elements. Other unmodeled external calls conservatively forget the contents of directly passed `int[]` arguments.

#### Class initialization and calls

Before entering `main`, creating an instance, invoking a static method or accessing a static field, `beforeUse` checks for application class initialization. A static call initializes the class that actually declares the method. For a class, the worklist processes its superclass and the interfaces that declare default methods before executing the class initializer. Creating an instance also uses this rule. The analysis marks the class as in progress before walking up to its superclass. If the superclass reads a field of that subclass, it sees the value stored so far, which can still be the default zero. The triggering instruction waits for the initializer's normal exit and receives its heap effects. At joins the solver intersects the definitely initialized classes and unions the possibly initialized classes. If the class may already be initialized, it also preserves the heap from the path that skips initialization.

Virtual calls use Tai-e dispatch and select the most specific applicable override of an interface default method. A normal application call passes heap and initialization effects back to the caller. The caller keeps its local snapshots and drops stale links to heap cells. For unmodeled library or native calls, `externalReturn` allows a normal successor and supplies an unknown value for a primitive result. General external heap effects and reference returns remain outside this model.

### 2. Discover equalities

[This implementation](../src/main/java/pku/IntEGraph.java) uses a shared graph for the worklist. Annotation verifiers build separate graphs so that a hypothesis cannot change the worklist's equivalence classes. `intern` indexes each operator and its canonical child classes. `union` merges classes and favors constant representatives. After a merge, `rebuild` rescans nodes, repairs keys and merges equivalent parents until no more merges occur.

| Pattern | Example | Mechanism |
| --- | --- | --- |
| Commutativity | `a+b = b+a` | Order the operands of addition and multiplication |
| Cancellation | `(a+b)-a = b` | Inspect equivalent child forms |
| Associativity and distribution | `a*(b+c) = a*b+a*c` | Explicit rewrites or sparse polynomial forms |
| Collecting terms | `3*a+2*a = 5*a` | Factor and fold constants, or sum coefficients directly |
| Integer division | `(a/b)*b+a%b = a` | Match dividend and divisor when the divisor is known nonzero |

#### How pure saturation works

For a direct JVM run, put system properties before `-jar`. The default is `-Dpku.egraph=true -Dpku.polynomial=false`. To tune expansion, use `-Dpku.saturation.rounds=8`, `-Dpku.saturation.nodes=384` and `-Dpku.saturation.matches=100000`. Set `-Dpku.polynomial=true` for the polynomial index or `-Dpku.egraph=false` for the baseline.

The default path in `IntEGraph` bypasses polynomial construction, indexing, rule learning and reduction, including in proof diagnostics. Inserting a term or merging an assumption starts `Saturation.run`. For example, the graph can add `a*b+a*c` for `a*(b+c)` and can also factor out a common operand.

Matching is incremental. `watch` records each binary node's index under both child classes. Each round takes a snapshot of the pending indices and matches them in insertion order. Newly generated nodes wait for the next round. Once matching finishes, the graph applies the pending unions and runs `rebuild` to restore congruence. Rebuilding still scans the full list of nodes.

After a union, `merged` combines the parent lists and marks both parents and grandparents for another match. The second level matters when a new equality `x == y` reveals a common factor in `x*u + y*v`. The two products can remain distinct, but their sum now admits factoring. A bit set deduplicates the affected nodes.

The round limit ends the current invocation. Pending work carries over to the next one. The generated-node and matching budgets are cumulative for the graph. Forks inherit the pending work and remaining budgets. Hitting either cumulative limit stops expansion, while the ordinary graph can still accept input terms, fold constants and maintain congruence within its overall size limit. The first cutoff logs `SATURATION_LIMIT` with the reason and counters. Pure mode never falls back to polynomial reasoning.

With `--polynomial on`, the same graph uses a bounded polynomial index in place of the expanding rewrite loop. The two paths can prove different identities. In particular, merging `3*x` and `3*y` alone does not merge `x` and `y` by congruence. The polynomial engine can cancel that odd coefficient under Java integer wraparound.

A polynomial maps a sorted list of factors to an integer coefficient. Both factored and expanded expressions keep their original nodes. The polynomial acts as a second index for equivalent nodes. Coefficients follow the selected arithmetic mode. Division and remainder are opaque to polynomial normalization. In particular, integer division cannot generally be distributed over addition.

### 3. Separate branch facts from identities

For an integer comparison, the worklist refines both operand ranges and signs on each edge. An empty intersection rules out that edge. On the true edge of `a == 2`, the current binding can temporarily refer to the constant 2. `narrowedFrom` retains the incoming expression as an additional proof. `JointValue.join` unions possible signs and references and retains only expressions justified on every incoming path. A branch fact never changes equality globally. See [AlgebraGuards](../experiments/a1/AlgebraGuards.java).

For an integer `switch`, `switchJoint` tests the case labels against the selector's sign and range. It binds the selector to the label on each feasible edge and refines the originating heap cell when possible. A known selector follows its matching case or the default. For an unknown selector the worklist conservatively keeps the default edge as well. Fall-through between case bodies follows the IR. The switch instruction itself adds no implicit sequential edge.

If a loop loses the expression for `x`, a single instruction reading `x` twice still reads the same value. A temporary placeholder allows `x-x` to fold to zero. Only a constant can escape this use of the placeholder.

### 4. Verify optional annotations

#### Loop proofs and exit projection

[Loop invariants](loops.md) must hold on entry and on every backedge. A real local used in an annotation must be defined on all paths reaching the loop header. For example, [HiddenSteps](../experiments/loops/a1/HiddenSteps.java) equates `x*x` and `4*y`. The verifier merges the two terms in the induction step. With polynomial optimization enabled, it also records their difference as zero so an expanded expression such as `x*x + 4*x + 4` can match `4*y + 4*x + 4`.

Handwritten [ghost variables](loops.md#ghost-变量) can tie several real variables to one symbolic value. [LoopHint.java](../src/main/java/pku/LoopHint.java) creates fresh symbols for each distinct call history known to represent a single invocation. Reprocessing a worklist node reuses these symbols. A history at the three-call cutoff or a site that may execute repeatedly cannot guarantee a unique invocation. The analysis skips the symbolic exit binding there and retains the ordinary worklist result. This representation includes ghosts, but only real locals can receive bindings at the normal exit. A `break` can leave before the invariant has been restored and bypasses this binding. A verified finite counter can also partition the worklist states by iteration.

At the normal exit, `bindExit` preserves known expressions for untouched locals. A syntactically modified local may also have recovered its earlier expression, as in `n++` followed by `n--`. The solver retains that expression when the proposed replacement is only a fresh symbol. It substitutes these expressions into the exit equations on that edge only. For example, if `n == saved` and `x == saved` and the loop leaves `n` untouched, the projected expression for `x` can use the incoming term for `n`, even though `saved` is hidden. The solver can keep both the projected expression and the reusable symbolic form for later arithmetic. It never merges an edge-specific fact into the shared graph. If substitution exhausts the expression budget, the symbolic form remains available.

#### Function proofs and unmet preconditions

[Function contracts](contracts.md) refer to parameter values at method entry. Each precondition equates two integer expressions. The verifier merges them only in the method's proof graph. When a branch introduces an equality, the verifier forks the graph so the merge stays local to that path. For equality or disequality, a constant nonzero difference in a graph fork can rule out the equality path. Signed ordering does not follow from the sign of a wrapped subtraction. The proof engine explores both successors of an undecided order comparison without importing the worklist's interval facts.

A return equality can be used only after proving all its prerequisites for the actual arguments. In [ContractVerifier.java](../src/main/java/pku/ContractVerifier.java), an unproved prerequisite gives that call a fresh unknown result. The caller can still prove `z-z == 0` for a single such result `z`. Two different calls get independent unknowns. If the caller directly returns an unknown and its proof fails, the diagnostic can identify the unmet prerequisite and the failed return goal. Only uses of a summary create proof dependencies. Failure of a dependency propagates to the callers that used it, including callers in the same recursive cycle.

In the main worklist, `call_joint` waits for a normal exit and transfers heap effects. If a precondition cannot be established, the caller keeps the ordinary analysis result. A verified summary describes normal returns and does not prove termination. [Automatic inference](inference.md) checks each loop candidate independently and can use a recursive candidate at a deeper invocation.

### 5. Combine polynomial equalities with optimization enabled

[Scaling](../experiments/loops/a1/Scaling.java) illustrates multiplication by a symbolic factor. A reducer matches the leading monomial of a rule inside a larger term, respecting repeated factors. It can subtract `n⁶*(area³ - volume²)` from `area³*n⁶` even when `n` might be zero. Cancelling a symbolic factor would require a different justification.

Congruence closure already combines equalities between represented terms. If `x*y == a` and `x*z == b`, the terms `a*z` and `b*y` need a common equivalent expression. The intermediate product `x*y*z` may be absent. The polynomial engine handles this case by comparing overlapping leading monomials. Subtracting `y*(x*z-b)` from `z*(x*y-a)` cancels `x*y*z` and yields a new zero polynomial `b*y-a*z`. This works for zero and nonzero `x`.

`IntEGraph.learn` queues the derived relation and checks it against earlier rules. `reindexPolynomials` merges previously created terms with the same reduced form, then `rebuild` propagates those equalities to parent nodes. The same machinery runs in contract proof graphs and on fresh symbols for verified loop exits.

Over mathematical integers, a polynomial equality can be divided by the common nonzero integer factor of all its coefficients. For example, `2*x == 2*y` implies `x == y`. The solver still cannot cancel a variable that might be zero.

With `--overflow`, coefficients are Java `int` values modulo 2³². Each nonzero leading coefficient factors into an odd unit and a power of two. Only the odd part is invertible. For a remaining factor 2ᵏ, reduction leaves the low k bits of the coefficient. Multiplying the rule by 2³²⁻ᵏ can eliminate its leading term and expose another constraint. These operations never divide by a variable.

Run the [standalone checks](../src/test/java/pku/PolynomialChecks.java) with JDK 17.

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/PolynomialChecks.java src/test/java/pku/SaturationChecks.java
java -cp build/demo pku.SaturationChecks
java -cp build/demo pku.PolynomialChecks
```

## Limits

- With polynomial optimization, a proof graph keeps up to 64 polynomial rules and examines at most 256 rule pairs. Each polynomial reduction stops after 32 substitutions. Incomplete reduction can leave valid equalities unproved.
- At the hard limit of 1,024 binary nodes, the graph reports `GRAPH_LIMIT`. It can still reuse existing nodes or apply direct simplifications, including constant folding and subtraction of identical terms. Other new expressions fall back to numeric transfer in the worklist. Polynomials admit up to 32 terms and 12 factors per term. Exceeding either limit can leave the whole subexpression as an atom.
- The main worklist supports integer switches. The separate loop and contract verifiers can reject a proof involving a switch or another unsupported jump. They can also stop when their path budgets run out.
- Joins and range widening can lose relationships. The [semantics tests](../tools/test_semantics.py) cover wraparound, casts, switch dispatch, class initialization and external integer returns in both engines. These checks do not establish soundness for arbitrary Java programs.
