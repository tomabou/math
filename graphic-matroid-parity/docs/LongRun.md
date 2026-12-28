# A family attaining the time bound of the checked solver

[GMP.LongRun.tight](../Tests/LongRun.lean#L1292) exhibits a single installed backend, a code tree $q$, a fixed expansion bound and a constant $C$ before quantifying over the input. Its all-input guarantee is for $P=\mathtt{Screen.compile}\ q$. Write $T(n,m)=n+m\sqrt n\ln(2n)$. On the family below, let $d$ sum the fixed-record costs of the last range's actual calls, including the final miss but excluding their outer loop control. If $E$ is the scalar event list for the whole run, then

$$
9 T(n,m)\le d\le |E|\le C T(n,m).
$$

The lower bound is specific to this implementation. It follows from an unconditional loop in the code. It says nothing about the minimum possible cost of solving graphic matroid parity.

## The input and the two scans

Fix $k\ge2$, let $\lambda=2k+1$ and $g=2k-1$. At a common center, give each of $g$ groups its own $\lambda+1$ leaves. Label the pairs $(e_i,e_{i+1})$ of consecutive spokes in each group, taking the even indices in increasing order and then the odd indices in increasing order, with one-based local indexing. Append $\lambda$ further spokes on fresh leaves, pairing the first with each of the others in order. Every occurrence of a repeated spoke is a fresh edge. The resulting connected multigraph has

$$
n=g(\lambda+1)+\lambda+1=\lambda^2-1,\qquad
m=g\lambda+\lambda-1=n-\lambda .
$$

Feasibility means that no two selected pairs use the same spoke. All keys are valid and distinct, and every vertex occurs. Sorting and lifting the labels preserve the entire mask. See [the parameters](../Tests/NearGrouped.lean#L142), [the graph](../Tests/NearGrouped.lean#L193), [the forest criterion](../Tests/NearGrouped.lean#L198), [the unchanged encoding](../Tests/NearGrouped.lean#L600) and [the return through the actual scatter](../Tests/LongRun.lean#L481).

The descending scan finds an optimum with $\nu=1+g(k+1)=k(2k+1)$ pairs. It takes the last appended label. The size test fails because $\nu<m$ and $2\nu+2<n$. The increasing scan takes $1+gk$ pairs, including the first appended label. A group with the even indices selected lacks exactly one pair. Its only perfect matching takes all odd indices, changing $\lambda$ labels. Every gain must finish at least one such group, and finishing that group alone suffices. Every shortest gain therefore finishes just one group, preserving the appended label. The final optimum differs from the descending scan's optimum. No hypothesis on ties among the groups is needed. See [both scans](../Tests/NearGrouped.lean#L621), [shortest moves](../Tests/NearGrouped.lean#L685) and [the returned selection](../Tests/LongRun.lean#L998).

## Requested and elapsed days

The [floor identities](../Tests/LongRun.lean#L534) yield $\lfloor\sqrt n\rfloor=2k$, $k-1$ short phases and $\lfloor(n-1)/(\lambda+1)\rfloor=g$. The latter attains the [graphic residual bound](../Tests/NearCapacity.lean#L16). In each earlier phase even one success would violate the lower bound on distance. Every cap is positive. The only table at that phase is empty and its fresh probe misses. [EmptyPhase](../Tests/LongRun.lean#L362) and [short_loop](../Tests/LongRun.lean#L431) include the actual quota adapter, tail check and loop costs.

Each of the $g$ successful long calls requests $n/2$ days. The [prefix identity](../Tests/LongRun.lean#L77) and [HitPrefix](../Tests/LongRun.lean#L107) certify $k$ complete Grow–Join days, then a hit on day $k$ counting from zero. Stopping gives the same state **and cost** as supplying the smaller bound $k+1$. The final miss executes all $n/2$ days. [History.rounds](../Tests/LongRun.lean#L736) gives the two totals

$$
(g+1)n/2=kn\quad\text{requested},\qquad
g(k+1)+n/2=n-(k+1)\quad\text{entered}.
$$

At $k=2$ this gives $n=24$, $m=19$, initial size $7$, optimum $10$, and $48$ requested versus $21$ entered. These counts concern only the last range. In input-label order, a 1 marking a selected pair, the two scans and output have masks

| Stage at $k=2$ | First group | Second | Third | Appended |
|---|---|---|---|---|
| Descending scan | 00111 | 00111 | 00111 | 0001 |
| Increasing seed | 11000 | 11000 | 11000 | 1000 |
| Returned optimum | 00111 | 00111 | 00111 | 1000 |

[Journey](../Tests/LongRun.lean#L205) records each actual call. [Journey.trace](../Tests/LongRun.lean#L293) proves the whole list of elapsed counts and [Journey.terminal](../Tests/LongRun.lean#L341) evaluates the loop including control. The [exact reached-day bound](../Tests/LongRun.lean#L165) uses the date read from the [returned flag](../GMP/Time/Search/Stop.lean#L17), as specified by [Solves.run](../GMP/Time/Search/Service.lean#L54). The terminal charge is $d+3g+6$. The additive six consists of three operations for computing the fuel, one binding and two tests on the final miss.

With $w=\lceil\log_2(2n)\rceil$, [the reached-day allowance](../Tests/LongRun.lean#L815) before the uniform multiplier is

$$
2kmw + (n+k-1)n^{1/4}\ \le\ 9mw\sqrt n.
$$

[Journey.work](../Tests/LongRun.lean#L302) sums the actual charges. [expand](../Tests/LongRun.lean#L819) evaluates their allowance and [allowance_le](../Tests/LongRun.lean#L849) proves the inequality. The $2k$ extra units in the round factor account for the $1+r$ in [Time.search](../GMP/Time/Units.lean#L17). In contrast, charging each requested day would give the round term $kn\,n^{1/4}$. [overcharge](../Tests/LongRun.lean#L899) proves that this term alone exceeds $A T(n,m)$ eventually for every constant $A\ge0$. This is a failed upper-bound calculation.

## An independent lower bound from executed instructions

A search runs its initializer before entering a day. It rebuilds the hierarchy by a fixed sequence of scans. The outer loop takes $8(w+1)$ passes regardless of how few clusters remain. The inner loop visits all $2n+1$ edge slots in reverse order. This is the number of edges of the [initial binary attachment tree](../GMP/Cluster/Comb.lean#L5), with one dummy leaf, one auxiliary root and two vertices per original vertex. [The test in each slot](../GMP/Cluster/Rake/Code.lean#L25) can skip a merge for a retired slot. Its guard and increment cost two at every iteration, even at an inactive slot. One call therefore costs at least $2(2n+1)\,8(w+1)\ge32nw$. In particular $d\ge64knw$. Since $\sqrt n\le3k$, $\ln(2n)\le2w$, $m\le n$ and $n\le knw$, we have $T(n,m)\le7knw$. This proves $9T\le d$. The costs are already present in the scalar trace. For $k=2$, the $4$ initializations use $56$ passes on $49$ slots each, contributing at least $21{,}952$ control events in all. No dummy instructions were added.

| Link in the proof | Source |
|---|---|
| The same five short programs and search operations as in the existence proof | [GMP.uniform_solver](../GMP.lean#L59), [combine](../GMP/Solver/Combine.lean#L19), [assembly](../Tests/LongRun.lean#L1082) |
| The installed methods' terminal call | [backend](../GMP/Panels/Schedule/Bridge.lean#L22), [Plant.methods](../GMP/Time/Search/Methods.lean#L51), [next_eq](../GMP/Time/Search/Service.lean#L45), [Engine.run](../GMP/Time/Search/Engine.lean#L28), [receipt_eq](../Tests/LongRun.lean#L149) |
| The actual vertex count in initialization | [Plant.init](../GMP/Time/Search/Plant.lean#L29), [boot_spec](../GMP/Time/Search/Boot.lean#L30), [initialization](../Tests/LongRun.lean#L1207) |
| Seed and construction of the hierarchy | [installed](../Tests/QuotaRounds.lean#L99), [routine](../GMP/Time/Search/ForgeWorks.lean#L154), [seed](../GMP/Time/Search/ForgeWorks.lean#L132), [setup](../GMP/Time/Search/ForgeWorks.lean#L81), [context](../GMP/Time/Search/ForgeReady.lean#L122), [mesh and preserve](../GMP/Time/Search/ForgeReady.lean#L74), [Cluster.setup](../GMP/Cluster/Build.lean#L26) |
| Exact dimensions for the rake passes | [Rake.build](../GMP/Cluster/Rake/Create.lean#L34), [Comb.setup](../GMP/Cluster/Shape.lean#L45), [dimensions_spec](../GMP/Cluster/Rake/Create.lean#L81), [rounds](../GMP/Cluster/Rake/Complete.lean#L18) |
| Fixed sweeps, loop pricing and sum | [step, pass and run](../GMP/Cluster/Rake/Code.lean#L73), [loopFrom](../GMP/Time/Program.lean#L65), [loop_floor, scans and rake_floor](../Tests/LongRun.lean#L1137), [Journey.floor](../Tests/LongRun.lean#L1224), [Executed.lower](../Tests/LongRun.lean#L1249) |
| Charge through restoration, scalar expansion and dispatch | [History.original](../Tests/LongRun.lean#L726), [realize](../Tests/QuotaScalar.lean#L24), [scalar_spec](../GMP/Execution/Scalar.lean#L129), [operation_order](../GMP/Execution/Scalar.lean#L146), [Screen.execution](../GMP/Screen/Dispatch.lean#L42), [Executed.paid](../Tests/LongRun.lean#L1269) |

The [additional four-test wrapper](../Tests/LongRun.lean#L964) is a separate case. At most one appended label is selected, so at least one private leaf is missing from the span. Neither spanning check can succeed. If the fixed enumeration threshold $L$ satisfies $L<m$, all four checks fail and the same continuation runs. [Executed.extra_paid](../Tests/LongRun.lean#L1277) preserves the lower bound in this version as well. The main inequality above uses only the checked solver with its initial descending scan.

