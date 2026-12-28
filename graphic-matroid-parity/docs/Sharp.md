# Tightness after guards and sparse-array checks

[Sharp.tight](../Tests/Sharp.lean#L70) uses the continuation from [LongRun.tight](../Tests/LongRun.lean#L1292) with the installed methods. Let $E$ be the original scalar trace on a valid input of $m$ pairs. [Normalization](../GMP/Strict/Scan.lean#L91) keeps the mask and gives a new count $L=|E|+A+4+6m$ with a fixed initialization cost $A$. The program uses only zero and one as index literals. Inserting guards and expanding fills into append loops preserves the answer.

A rejected access may become cheaper. Let $b$ be the fixed-record count before inserting guards, $g$ the scalar count just after inserting them, and $S$ the final count with checked sparse routines. For the same input,

$$
|E|\le L\le\kappa b\le\kappa g\le12\kappa S,
\qquad 2S\le15L.
$$

[Scalar expansion](../GMP/Execution/Scalar.lean#L129) supplies $\kappa$, [explicitPrice](../Tests/GuardCosts.lean#L147) gives $b\le g$, and [Blocks.lengths](../GMP/Bounded/Blocks.lean#L44) gives $g\le12S$. For example, a rejected sparse read costs two events after checking and 24 before. [Floor.stable](../Tests/GuardCosts.lean#L184) combines the comparisons in both directions for a single checked execution.

On the grouped stars let $\lambda=2k+1$ with $k\ge2$. There are $2k-1$ successful long searches and one miss. The [initialization scans](../Tests/LongRun.lean#L1224) on these $2k$ calls already give [$9T\le |E|$](../Tests/LongRun.lean#L1249), where $T=n+m\sqrt{n}\ln(2n)$ is the [target bound](../GMP/Time/Input.lean#L19). Thus $9T\le K S$ for a fixed positive integer $K$. The [strict outcome](../GMP/Strict/Solver.lean#L20) applies to all valid inputs and gives $S\le CT$ for $n>0$. Both $C$ and $K$ precede all input choices. The lower bound concerns this particular implementation.
