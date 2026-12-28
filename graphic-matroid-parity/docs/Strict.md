# One guarded run including the endpoint scan

[`GMP.safeguarded`](../GMP.lean#L134) in [the expanded statement](../GMP/Strict/Solver.lean#L41) concerns a single program and the physical event sequence of its execution. It combines the guarantees of [Safe.md](Safe.md) with a lower bound on the actual loads at the beginning of the algorithm. It uses the same first scan that supplies the mask to the cardinality test. Each of the original $4m$ endpoint reads is still present, and a length read now precedes it.

## What is fixed before the input?

The proof starts from the screened solver. Its first pass tries the labels in reverse order. A second pass counts the chosen labels and tests an upper bound. The continuation is used if that test fails.

[Strict.apart](../GMP/Strict/Reader.lean) factors the actual loop body into its endpoint calculation and the rest of the offer. The latter includes finding the four representatives and committing or discarding the tentative pair. It contains no index literals above one. The new endpoint calculation uses exactly the same two calls of `Screen.edge`. In computing $4i$ it constructs $2=1+1$ and $4=2+2$. For the second edge it computes $2=1+1$ before adding the offset. With a binding after each addition, the new cost before array guards is six extra events per label. The initial division of the array size by four needs four additional events, once per invocation of the solver.

[Strict.normalized](../GMP/Strict/Scan.lean) runs the [literal compiler](Constants.md) on the cardinality test and remaining code as one procedure. Its initialization has a fixed cost $A$ determined by the code. For a valid array with $m$ pairs, the exact change in the trace length before guard insertion is

$$
    A+4+6m.
$$

The output is unchanged. The proof also covers arrays of arbitrary length using the quotient of the length by four.

## What survives the translations?

The proof now applies the translation replacing fills by appends and inserting array and divisor guards. It uses the checked sparse routines for the physical execution. It would be insufficient to deduce a load lower bound from an upper bound comparing the two trace lengths. For instance, a rejected sparse query can cost less after the change.

[Strict.reader_events](../GMP/Strict/Block.lean) calculates a block of the actual trace. For label $i$ the four indices are $4i$ through $4i+3$. Each is in range. At each one the translated code loads the length, binds it, compares the index, takes the branch and loads the endpoint. Thus four of the eight loads in this block fetch the endpoints. Its total length is $18+6+16=40$.

[Strict.Seen](../GMP/Strict/Route.lean) follows an ordered subsequence through the calls of the translated program. For instance, a proof about the second part of a composition uses the equality of the results of the first part under the two semantics. It needs no assumption that their traces have equal length. [The loop argument](../GMP/Strict/Traversal.lean) maintains the original input and its pair count. Before iteration $j<m$ the label is $m-(j+1)$. This proves the required range checks for the four slots of each label. The rest of an offer, as well as the following computations, may contribute further events. The concatenated $m$ blocks form an ordered subsequence of the complete trace. They need not be consecutive.

The conclusion uses no layout premise on the continuation. It gives $8m$ as a lower bound on the actual load count, includes the original [eighteen-event patterns](../GMP/Locality/First.lean), and gives the same mask as every successful original observation. On a forest of all pairs, changing a single endpoint to create a loop forces the guarded solver to return a different mask.

The trace stores operation classes. The [handoff lemma](../Tests/GuardedReads.lean#L36) checks the values passed to the next step as well. At iteration $i<m$ that step receives exactly the four original endpoints of label $m-(i+1)$, in order, including any repetitions.

## Literal values and assignments

[The literal test](../Tests/LiteralBits.lean#L107) reconstructs each admitted literal with one bit per scalar field, including all constants on unselected paths. The [name bound for the guarded execution](../Tests/SafeNames.lean#L159) charges each new array name to an assignment in the checked log. It applies even when a rejected sparse read shortens that log. [Matching those names to the nested values](../Tests/SafeNames.lean#L167) still uses the [separate layout derivation](Ownership.md).

[Applying the two tests](../Tests/GuardedSyntax.lean#L10) to the public solver preserves all conclusions on one program and log. In detail, let $b$ be the next available name, starting at one for the input array. Then $b$ is bounded by one plus the number of assignments. Each of the $m$ disjoint blocks contributes at least 23 events of other kinds, so $23m+b\le |E|+1$ for the [actual checked log](../Tests/SafeNames.lean#L203) $E$.

## The coefficient

[Strict.charge](../GMP/Strict/Charge.lean) uses the original ordered subsequence to obtain $18m\le L$ for the old cost $L$. If $L\le CR$ for the time allowance $R\ge1$, then

$$
   L+A+4+6m \le \left(\frac43 C + A + 4\right) R.
$$

The ordinary guards and initialization by appending cost at most a factor five. Substitution of the checked sparse routines costs at most another factor $3/2$. The final coefficient is therefore $(15/2)(4C/3+A+4)$. The full theorem also includes the independent allowance for structural visits and address arithmetic.

## The reverse comparison

A key check can replace a read of a large record by a shorter sequence, so the number of scalar events can decrease. The comparison uses the original **fixed-record** price as an intermediate bound. [The guarded evaluation](../Tests/GuardCosts.lean#L147) costs at least this much. An invalid operation pays for its test. The new initialization loop pays for each of the former writes, and every successful scalar access still pays for at least one field. The proof follows both kinds of loop, including the same final flag in a loop with early stopping.

With $L'$ denoting the scalar charge immediately before the guards and $S$ the final checked charge, [Floor.stable](../Tests/GuardCosts.lean#L184) gives one constant $K>0$ for all inputs of a fixed program and shows

$$
L'\le K S,\qquad 2S\le15L'.
$$

The first comparison uses the expansion coefficient for that program and a factor twelve for a rejected sparse read. The second uses the upper factors five and $3/2$ from the implementation proofs. Both bounds apply to the same unique execution. The [application to the grouped stars](Sharp.md) gives matching orders of growth even with all checks in place.
