# From one execution to the time bound

The most useful equality to inspect is [`GMP.Capped.Laws.tally`](../GMP/Capped.lean#L27). On a reduced input it obtains a report, its correctness proof and the operation count from one call of the checked driver. If `z` is that call's result, it proves both

```lean
z.1 = GMP.mask report.answer
z.2 = setup G + prices.measured
```

Beyond the cutoff, the [report](../GMP/ExecutionTrace.lean#L47) lists successful single augmentations. The [cost sum](../GMP/Time/Total.lean#L22) also includes the final failed search, exactly once, as `finalCheck`. The second equality is an identity of actual charges. Inequalities bounding those charges come later.

## How the fixed program is obtained

The [raw statement](../GMP/Solver/Main.lean#L19) measures scalar events. The estimates for the continuation in this guide count fixed-format records. The initial test on the original input already counts scalar events. The [field-by-field expansion](../GMP/Execution/Scalar.lean#L129) multiplies the upper bound by a constant fixed by the procedure and preserves the mask for every input.

Follow [`GMP.main`](../GMP.lean#L70) through [`uniform_solver`](../GMP.lean#L59) to [`combine`](../GMP/Solver/Combine.lean#L19). The names `Conditional` and `Implements` encountered in intermediate statements are interfaces between proofs. [`assemble`](../GMP/Panels/Schedule/Shelf.lean#L499) obtains the five procedures, a common coefficient and a fixed logarithm exponent. [`solver_of_clients`](../GMP/Panels/Schedule/Bridge.lean#L70) applies the implementation theorem to the chosen procedures. The root supplies every argument.

| Code path | Source of the procedure | Use |
| --- | --- | --- |
| H1 | [`Records.short_program`](../GMP/Panels/Direction/Geometry.lean) | First range, rule S |
| J2 | [`Press.two_name_program`](../GMP/Mid/Finish.lean) | Second range, rule S |
| J3 | [`Third.three_name_program`](../GMP.lean#L55) | Third range, rule T |
| Q1′ | [`Sunrise.plain_program`](../GMP/Sunrise/Programs.lean#L19) | Fourth range with the larger list parameter |
| Q6 | [`Sunrise.packed_program`](../GMP/Sunrise/Programs.lean#L21) | Fourth range with the smaller list parameter |
| U1 | [`Search.U1.correct`](../GMP/Time/Search.lean#L29) | Synchronized search, checks and final single augmentations |

See the [structure](Structure.md), [comparison](Comparison.md), [search](Search.md) and [near-range](Near.md) guides for the implementations. In the [backend](../GMP/Panels/Schedule/Bridge.lean#L22), `freeze` is part of the table call. The other two driver operations are `probe` and `next`. The ordered search interface also certifies a paired-state method `both`. It is useful to distinguish the four certified methods from the three fields of the final backend.

## Initialization, limits and termination

Let $n,m$ now denote the counts after simplification. If there are surviving pairs, $0<n\le4m$ and $0<m\le n^4$. The [greedy scan](../GMP/Greedy.lean#L122) starts the next phase with no augmentation of length one. Set $w=\lceil\log_2(2n)\rceil$ and $X=\sqrt n$. The [driver](../GMP/Outer/Code.lean#L34) visits lengths $\ell=2i+3\le X$. It repeats the current length when a batch reaches its cap. On exhaustion it probes the *decoded* selection and repeats only on a hit. The last loop requests one shortest augmentation at a time and stops on a miss.

The loops have explicit bounds. The per-length loop and the final loop each allow $\lfloor n/2\rfloor+1$ visits. Continuing requires a gain, each gain adds a pair, and a feasible selection has at most $\lfloor n/2\rfloor$ pairs. The extra visit allows a final test. [`Capped.Phase`](../GMP/Capped/Phase.lean) and [`Capped.Terminal`](../GMP/Capped/Terminal.lean) prove the behavior of those bounded loops. The mathematical [replay](../GMP/Correctness.lean#L258) gives [optimality](../GMP/Correctness.lean#L271). A fuel bound alone could establish termination without establishing optimality.

With $a_0=n^{1/8}$, $a_1=n^{3/13}$ and $a_2=n^{999/2000}$, the policy is as follows. The table uses $K$ for the restart multiplier.

| Length | $K$ | Cap $b$ |
| --- | ---: | --- |
| $3\le\ell\le a_0$ | $\ell$ | $n+1$, never reached |
| $a_0<\ell\le a_1$ | $\ell$ | $\lfloor(n^{63/64}/\ell)^{1/2}\rfloor$ |
| $a_1<\ell\le a_2$ | $1$ | $\min(\lfloor(n^{63/64}/\ell)^{2/5}\rfloor,\lfloor n/\ell^2\rfloor)$ |
| $a_2<\ell\le X$ | $1$ | $\lfloor n/\ell^2\rfloor$ |
| $\ell>X$ | — | One augmentation |

[`Outer.configure`](../GMP/Outer/Params.lean#L38), [`Outer.power`](../GMP/Outer/Powers.lean#L20) and [bisection](../GMP/Outer/Bisect.lean) compute these choices by index arithmetic. The first three comparisons use $\ell^8\le n$, $\ell^{13}\le n^3$ and $\ell^{2000}\le n^{999}$. The two real quotas are implemented by testing $b^u\ell^{64}\le n^{63}$ for $u=128,160$. Powers use fixed chains of charged multiplications. The fourth range uses $(b+2)^{10000}\le w$ to choose Q6. Real powers, logarithms and square roots in estimates supply no primitive operations to the driver.

[`Capped.limit`](../GMP/Capped/Policy.lean#L19) and the [adapter](../GMP/Capped/Adapter.lean) impose the second constraint $b\ell^2\le n$ in J3. This pays for $O(b\ell^2 w)$ work in preparing realizations. The modified cap changes how often a batch fills. [`Capped.Count`](../GMP/Capped/Count.lean) checks both cases. The older single-quota estimates are still valid for a batch's cost by monotonicity. The visit count needs the separate estimate below. The [31-vertex example](Quota.md) gives the two cap calculations, the charge to enter a phase and the extra cost per table.

## Counting visits

At length $\ell$ let $d_\ell$ be the initial deficit from optimum and $t_\ell$ the total gains. The [trace](../GMP/Time/Trace.lean#L23) records $t_\ell+d_{\ell+1}\le d_\ell$ and $\ell d_\ell\le n$. Empty or skipped lengths are allowed. [`Restart.Schedule`](../GMP/Restart.lean#L174) says that every continuing visit gains at least one, each full visit gains at least $b$, and after an underfilled visit with gain $q$ the total of all later gains at this length is at most $Kq$. The last condition comes from the two closure rules.

If $u_\ell$ is the number of underfilled visits, [`Schedule.under_le`](../GMP/Restart.lean#L274) gives

$$
u_\ell\le K(1+\lfloor\log_2\max(1,t_\ell)\rfloor)+2.
$$

A length without a gain can still cost a batch. This is one reason to retain the additive terms.

For the full visits use the harmonic mass $H_d=\sum_{q=1}^d1/q$. A length with $t_\ell$ successes consumes at least $t_\ell/d_\ell$ of that mass if $d_\ell>0$. [`pay_wins` and `sum_charge`](../GMP/Time/Trace.lean#L120) implement the estimate without dividing by a possibly zero deficit. In J2,

$$
d_\ell/b\le 2n^{1/2+1/128}\ell^{-1/2}\le 2a_2.
$$

In J3 the corresponding bound is $2\max(n^{3/5+1/160}\ell^{-3/5},\ell)\le 2a_2$. The second term is essential when the square constraint gives the smaller quota. [`third_gap`](../GMP/Capped/Count.lean#L26) handles exactly this split. [`count_j3`](../GMP/Capped/Count.lean#L55) gives at most $8a_2w$ visits throughout J3.

## Summing costs

The [unit costs](../GMP/Time/Units.lean#L17) use a single fixed exponent $c$ for logarithmic factors, including the initial synchronized search. The estimates for an entire input use those units multiplied by actual visit counts.

1. **H1.** One table costs $\widetilde O(m n^{1/64}\ell)$. Multiplying by $O(\ell w)$ visits per length and summing to $a_0$ gives $\widetilde O(m n^{25/64})$. See [`sum_h1`](../GMP/Time/Short.lean#L64).
2. **J2 and J3.** For $q=2$ and $q=5/2$, respectively, $n^{1/64}\ell b^q\le n$. The resulting per-table upper bound is $\widetilde O(mn^{1/4096})$. The two relevant exponents satisfy $999/2000+1/4096<1/2$. Thus [`shortScale_le`](../GMP/Time/Charges.lean#L24) can absorb a fixed power of the logarithm. Its constant is uniform in the input.
3. **Q1′ and Q6.** In band $X/2^{j+1}<\ell\le X/2^j$ the cap is at least $4^j$. The integer [`near_one`](../GMP/Time/Near.lean#L61) estimate bounds the number of visits times $4^j$ by $(2j+3)4^j+2t_\ell$. Over the band the gains are at most $2^{j+1}X$. Thus [`sum_band`](../GMP/Time/Near.lean#L84) gives at most $7(j+1)X/2^j$ visits. On the Q1′ branch the failed size test bounds the logarithmic overhead by a power of $j+1$. The [geometric moment](../GMP/Time/Near.lean#L42) converges for each fixed exponent. The remaining terms use $(b+2)^{140}=O(n^{140/1000})$ and $\ell\le X$.
4. **Single augmentations.** The initial deficit here is at most $X$. The length before a gain at deficit $d$ is at most $n/d$. The harmonic sum bounds the number of successful rounds by $O(nw)$, and the final miss takes $O(n)$ rounds. Apply $O(mw+(1+r)n^{1/4})$ per search with $r$ rounds. Since $n\le4m$, the total stays $O(mwX)$. See [`sum_long`](../GMP/Time/Contracts.lean#L71) and [`sum_single`](../GMP/Time/Charges.lean#L144). For the sharper estimate in Section 15, [Observed.sharp](../Tests/Days.lean#L505) bounds the number of rounds, including the final miss, by $\sum_{d=1}^{D}\lfloor\nu/d\rfloor+\lfloor n/2\rfloor$ where $D$ is the deficit at entry and $\nu$ is the optimum. [Counting the body calls](Days.md) uses the actual stop flags. The [grouped stars](LongRun.md) show how much work is avoided on early returns, and why rebuilding the cluster tree at each call can still attain the time bound.

[`Capped.measured`](../GMP/Capped/Ledger.lean#L20) obtains the bill for the actual schedule. [`split_sum`](../GMP/Capped/Split.lean#L35) keeps the J3 charges separate, with the same deficits elsewhere. [`Time.reduced_bound`](../GMP/Time/Total.lean#L74) bounds the other charges, including the final miss. [`Capped.price_bound`](../GMP/Capped/Split.lean#L84) recombines both components. These are internal estimates. The unconditional solver obtains their hypotheses from the implementation.

## Matching as an input example

Section 1 of the paper starts from an ordinary matching instance on $v$ vertices with $e$ edge labels. Let $u$ be the array of its $2e$ endpoints. Output the vertex count $2v$ and, at each slot $i<4e$, the single entry

$$
 u[\lfloor i/2\rfloor]+(i\bmod 2)v.
$$

For original edge $xy$ the two new edges are $(x,x+v)$ and $(y,y+v)$. Sharing an endpoint in matching is exactly the obstruction of a parallel pair in the new graph. The [correspondence](../Tests/RawMatching.lean#L35) preserves the original selection mask. The transformation takes [at most $10+64e$ fixed-record operations](../Tests/RawMatching.lean#L131). The [composed bound](../Tests/RawMatching.lean#L152) charges one more assignment and the solver on the original parity dimensions $N=2v$ and $M=e$, including multiplicities and isolates.

## Return to the original labels

Write $N=n_{\rm in}$ and $M=m_{\rm in}$. The stable passes sort original labels by [canonical keys](../GMP/Reduction/Array/Input.lean#L105), retaining the [least label](../GMP/Reduction/Array/Flags.lean#L144) of each usable key. The [array sort proof](../GMP/Reduction/Array/Order.lean#L116) uses a list sort to specify the answer. Its bound $71+44N+351M$ counts the actual array passes. The [endpoint rewrite](../GMP/Reduction/Array/Build.lean#L17) reads the four original slots of each survivor in order and replaces each vertex by its new number.

The following bounds count the reduction and restoration outside the reduced call. They exclude the initial reverse scan. The first three rows are cumulative. The last two rows include one assignment apiece to bind the arrays for conversion. The conversions alone cost $5+9m$ and $5+10M$ when called.

| Stage | Fixed-record bound |
| --- | --- |
| [Mark surviving labels and active vertices](../GMP/Reduction/Array/Vertices.lean#L133) | $83+47N+507M$ |
| [Number and rewrite](../GMP/Reduction/Array/Build.lean#L138) | $106+65N+605M$ |
| [Return an all-false mask or lift the selection](../GMP/Reduction/Array/Lift.lean#L133) | $119+65N+617M$ |
| [Import the reduced mask](../GMP/Reduction/Array.lean#L28) when called | $6+9m$ |
| [Export the original mask](../GMP/Reduction/Array.lean#L34) | $6+10M$ |

As $m\le M$, [`publicSolver_spec`](../GMP/Reduction/Array.lean#L47) gives $131+65N+636M$ for the whole wrapper. The reduced counts never increase. The [width bound](../GMP/Time/Scale.lean#L89) relates $w$ to the natural logarithm. [`publicSolver_solves`](../GMP/Reduction/Array.lean#L103) uses these facts to return to the original input parameters, including instances with no surviving pairs and the zero-vertex case. This is the final step of [`Capped.solves`](../GMP/Capped.lean).

[Simplifying first](Simplified.md) gives a second estimate for the same wrapper. Only the reduced call carries a product involving a square root and a logarithm. The simultaneous bound in [`GMP.simplified`](../GMP.lean#L110) also covers initialization and guarded sparse accesses.

## The initial test on the original labels

The [additional stopping test](Screen.md) runs before the wrapper. It uses the original graph, retaining the endpoints. In the scalar convention [`front_spec`](../GMP/Screen/Dispatch.lean#L64) bounds the cost, including dispatch, by $32+10N+105M+28M w(N)$ for $N>0$, with $w(N)=\lceil\log_2(2N)\rceil$. When $N=0$ the only valid input has $M=0$ and [the exact count](../GMP/Screen/Exact.lean#L224) is 31. On a hit, [`optimum`](../GMP/Screen/Bound.lean#L9) settles the instance. On a miss, [`benefit`](../GMP/Screen/Verify.lean#L11) uses the same dimensions for both summands. The [extra coefficient](../GMP/Screen/Bound.lean#L38) is $175(1+2/\ln 2)$, independent of $N$ and $M$. It even covers the constant allowance on the empty graph.

For $N>0$ write $A=\min\{2m+1,\max(1,n)\}$, where $n,m$ are the dimensions that simplification would produce even if the initial test succeeds. The [component bound](../Tests/RawUpper.lean) gives the full estimate

$$
 O\!\left(N+M\log(2A)+m\sqrt n\,w\right).
$$

Here $w=\lceil\log_2(2n)\rceil$ for a nonempty reduced call. Drop the last term if the reverse scan succeeds or no usable pair survives. In the latter case the output has $M$ false entries. The first scan also takes linear time if the number of usable pair types is bounded, as explained in [the comparison](Simplified.md).

In [the variant with four tests after simplification](Compact.md) the only nonlinear charge concerns the reduced graph. If it has $a$ vertices and $k>0$ pair labels and returns $q$ pairs, the wrapper costs exactly $131+59N+517M+116k+6a+3q$ scalar events. [The equation for the certified program](../GMP/Compact/Equation.lean#L28) adds the charges of all attempted tests and the general continuation, if entered.
