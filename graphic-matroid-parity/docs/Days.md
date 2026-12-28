# The final range, counted by rounds entered

This note concerns the single-augmentation loop of §15. Let $n,m$ be the reduced dimensions, $\nu$ the optimum number of pairs, $D$ the deficit on entry to the loop and $w=\lceil\log_2(2n)\rceil$. The loop is reached only if the initial screen fails and at least one pair survives simplification.

## Two bounds for the same run

The main proof already accounts for early stopping. The [engine](../GMP/Time/Search/Engine.lean#L28) receives the limit $\lfloor n/2\rfloor$ but [the pricing induction](../GMP/Time/Search/Stop.lean#L34) pays for the elapsed prefix. Only afterwards do [Agrees.span](../GMP/Time/Search/Finish.lean#L113) and [Solves.terminal](../GMP/Time/Search/Service.lean#L99) round up the allowance to the distance $\lambda$ on a hit and to $n$ on a miss. The [outer loop](../GMP/Capped/Terminal.lean#L25) separates the single miss. For successes [length_sum](../GMP/Time/Trace.lean#L161) bounds the sum of distances by $2nw$. [sum_long](../GMP/Time/Contracts.lean#L71) and [sum_single](../GMP/Time/Charges.lean#L144) use this estimate. This suffices for the main theorem.

[Days.Observed.sharp](../Tests/Days.lean#L505) retains the exact counts. With $R$ the total number of rounds entered in this range, it gives $D\le\lfloor\sqrt n\rfloor$, exactly $D+1$ calls, and

$$
R=\sum_{\text{hits}}\frac{\lambda+1}{2}+\lfloor n/2\rfloor
\le\sum_{d=1}^D \left\lfloor\frac{\nu}{d}\right\rfloor+\lfloor n/2\rfloor
\le\nu H_D+\lfloor n/2\rfloor .
$$

Both sums over successes are empty when $D=0$. At a hit the deficit $d$ is one plus the remaining list length. Shortestness supplies the lower bound $\lambda$ on any gain. Take the final optimum as the comparison target in [Lower.deficit](../GMP/Distance.lean#L61), giving $d(\lambda+1)\le2\nu$. The integer estimate and harmonic sum follow by [induction on the route](../Tests/Days.lean#L35). This argument applies to any [driver replay](../Tests/Days.lean#L76), regardless of ties.

## How to verify that the counts are real

1. [depth](../Tests/Days.lean#L279) follows the body and stopping Boolean in [untilFrom](../GMP/Time/Program.lean#L77). It never consults the date in the reply. [depth_eq](../Tests/Days.lean#L300) and [readout](../Tests/Days.lean#L329) show that this count equals [elapsed](../GMP/Time/Search/Stop.lean#L17). An interruption at zero-based date $j$ counts as $j+1$ calls to the round body. [exact_tag](../Tests/Days.lean#L97) uses UMP's *HIHitShape.lean*, theorem *HI.Reverse.hit_shape*, for $\lambda=2j+1$.
2. [loop](../Tests/Days.lean#L161) unfolds the real terminal loop and matches each selected set to the deterministic search result. [Final](../Tests/Days.lean#L377) connects this run to the sequence of body counts. The counts and lists are proof observations. The algorithm does not materialize them. The fixed-record charge for the loop is the sum of the bills of these calls plus $3D+6$ for control and fuel.
3. [measured](../Tests/Days.lean#L123) keeps the exact round count through decoding. Summing the [search charge](../GMP/Time/Units.lean#L17) gives $(D+1)mw+(D+1+R)n^{1/4}$ before the common coefficient. [Final.paper](../Tests/Days.lean#L415) bounds the allowance by $(1+\sqrt n)mw+3n^{5/4}w$ and [Final.running](../Tests/Days.lean#L447) includes loop control.
4. [checked](../Tests/Days.lean#L604) fixes a single program and an all-input time bound before considering any graph. For each input reaching the last range it supplies [Observed](../Tests/Days.lean#L480) on the actual reduced graph. [branch](../Tests/Days.lean#L561) links that report to the returned original labels and shows that the terminal bill is covered by the scalar trace.

This is a separate refinement of the timing argument. The main theorem does not import this test.
