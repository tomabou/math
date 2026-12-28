# What the reduction saves

The program in [`GMP.simplified`](../GMP.lean#L110) starts by grouping labels. The [main program](Screen.md) can stop after its reverse scan of all original labels and the subsequent mask count. Both programs solve the same problem, and they may return different maximum masks.

Let $N,M$ be the original vertex and pair counts. Let $n,m$ count the active vertices and the retained labels after simplification, as in Section 15 of the paper. For the first program, one constant and the length of one scalar event list satisfy both bounds

$$
 |E|\le C \min\{R,P\},\qquad
 R=N+M\sqrt N\log(2N),\qquad
 P=1+N+M+m\sqrt n\log(2n).
$$

Use $R=1$ for $N=0$ and omit the final term of $P$ for $n=0$. Lean uses natural logarithms here. The [input](../GMP/Simplified/Solver.lean#L16) consists of $N$ and the flat endpoint array. The [minimum](../GMP/Simplified/Rate.lean#L23) appears only in the estimate. The program need not evaluate either expression.

## Why the multiplicities disappear

After sorting the endpoints within each edge and the edges within a pair, a usable key describes two distinct two-element subsets of the vertices. These subsets may meet. [Two equal keys](../GMP/Normalize.lean) give parallel copies of an edge. A forest can contain at most one, and changing the selected copy preserves feasibility. The program keeps the first original label of each usable key, preserving the original edge slots for the reduced computation.

Every retained label therefore gives a different element of the family of two-element subsets of the two-element subsets of the active vertices. In particular,

$$
 n\le 4m,\qquad m\le \binom{\binom n2}2.
$$

The [injection](../Tests/Density.lean#L86) includes shared endpoints. [Listing all ordered four-tuples](../Tests/Density.lean#L149) gives every unordered pair of distinct edges. This attains the second bound on every vertex set of size at least three. The solver uses just [the weaker fourth-power bound](../GMP/Preprocess.lean#L47).

For instance, $(01,12)$, $(21,10)$ and $(12,01)$ all give the same key. On an input consisting of these pairs with any multiplicities and at least one occurrence, exactly three vertices and one label survive. The procedure pays for every original occurrence and returns $M$ bits. It solves only a constant-size reduced problem, so its cost is $O(1+N+M)$. This conclusion also holds for repetitions of any fixed number of usable types, with arbitrary additional unusable pairs and isolated vertices.

With precisely the three labels above in the indicated order on three vertices, the decreasing scan succeeds with mask `001`. Simplification keeps the first original label, so the simplify-first program returns `100`. Each answer is optimal.

The [version with four stopping tests](Compact.md) also satisfies both bounds. It can return the full observed trace when there are few surviving types. Its [exact charge](../GMP/Stable/Price.lean#L49) includes writing the output mask in original label order.

The first reverse scan also runs in linear time for a fixed number of usable types. Let $j$ count accepted pairs at any point of this scan. Replacing each by its representative gives a feasible selection after simplification. Hence $j\le m$ and $2j+1\le\max(1,n)$. Every tree in the current forest has at most $2j+1$ vertices, so union by size gives the [bound on all strict parent steps](../Tests/RawUpper.lean)

$$
 D\le 4M\left\lfloor\log_2\min\{2m+1,\max\{1,n\}\}\right\rfloor .
$$

The proof uses the reduced counts only for analysis. The reverse scan reads all $M$ original labels.

## Can the reverse scan cost more than the simplified bound?

Yes. Here is a family where the scan takes $\Theta(M\log M)$ events and $P=O(M)$. Take $s=2^h$ for $h\ge1$, two copies of vertices $0,\ldots,s-1$ and one isolated vertex. Each pair specifies one edge and its counterpart in the other copy. Describe the pairs in **trial order**, the reverse of input order.

Start with the whole interval $[0,s)$. For any interval of length at least two, process its left half, then its right half, then join their final vertices with the left one first. Stop the recursion at singletons. Every trial joins two equal-sized components at their roots and makes the right root the new root. This takes $s-1$ pairs, with no strict parent step in any lookup. Vertices $0$ and $1$ now have depths $h$ and $h-1$ in each copy.

Finally try $s^2$ further copies of the first pair. Each rejection repeats all four walks, since no path compression takes place. The [exact event count](Screen.md#a-hand-count) has

$$
 N=2s+1,\qquad M=s-1+s^2,\qquad q=s-1,\qquad D=(4h-2)s^2.
$$

Even though the first forest is optimal, $N>2q+2$ and $M>q$, so execution continues. The [simplified graph](../Tests/RawSize.lean#L95) has $2s$ vertices and $s-1$ pairs. Here the bound on $D$ is $4Mh$, and $D/(4Mh)$ tends to one as $h$ grows. [The sharpness check](../Tests/RawScan.lean#L760) rules out every smaller nonnegative rational coefficient in the bound on $D$ for arbitrarily large retained counts. The initial test alone can exceed the entire simplify-first allowance by an unbounded factor. [The Lean certificate](../Tests/RawScan.lean#L540) works for every positive height. [The separation theorem](../Tests/RawScan.lean#L677) compares the trace of `Screen.compile` with the trace of its own continuation on exactly the same input.

One can even compare two executions that use the identical scalar continuation $p$. Given a solver satisfying the reduced estimate, [the comparison theorem](../Tests/RawCosts.lean#L112) chooses its simplify-first implementation $p$ and compares it with `Screen.compile p`. Both are optimal and meet the original bound. On a miss they return the same mask and [the full event list of $p$](../Tests/RawCosts.lean#L49) is a suffix of the other list. For every $B\ge0$ there is such a miss where the additional prefix alone costs more than $B$ times the sum of $P$ and the actual number of events of $p$. This comparison concerns the scalar programs before the optional guards and initialization steps.

## Why both bounds hold on one run

1. [Stable passes and restoration](Timing.md#return-to-the-original-labels) take at most $131+65N+636M$ fixed-record operations. Since $P\ge 1+N+M$, this is at most $636P$.
2. The reduced call is absent when $m=0$. Otherwise [the call bound](../GMP/Simplified/Linear.lean#L17) is at most $C_0(2/\log 2)P$ for a fixed $C_0$. Here $n\le N$, so $n+m\sqrt n\log(2n)\le P$. [Adding the two bounds](../GMP/Simplified/Linear.lean#L34) gives $AP$ with $A=636+2C_0/\log 2$.
3. [The original estimate](../GMP/Reduction/Array.lean#L103) gives $BR$ for that same wrapper. The two nonnegative coefficients give the [combined bound](../GMP/Simplified/Linear.lean#L45) $(A+B)\min\{R,P\}$.
4. [Scalar expansion](../GMP/Simplified/Scalar.lean#L20) preserves the answer and multiplies this coefficient by a program-dependent constant. Since $\min\{R,P\}\ge 1$, the [initialization and guards](../GMP/Simplified/Prepare.lean#L16) also fit. The [checked sparse routines](Safe.md) increase the length by at most a factor of $3/2$.
5. [The final statement](../GMP/Simplified/Solver.lean#L35) uses the execution relation with these actual routines, and includes additional constant costs per visit and event. Each valid input gives a unique result and event list. The returned bits select an acyclic maximum collection of original pair labels.

