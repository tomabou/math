# What one load can reveal

The scalar evaluator can read one record of a specified scalar format. Operating on the shape of an array, for example reading its length, never reveals an entry. Could a more complicated program still inspect a vector at unit cost by passing its handle through frames, losing and retrieving a temporary variable, or encoding intermediate values in an integer? The results here give a necessary condition on any such computation. They do not require an upper bound on the size of one arithmetic value.

## The observation made by one execution

[Locality.program](../GMP/Locality/Program.lean) applies to a program equipped with an [Ownership.Typed](../GMP/Ownership/Grammar.lean) layout derivation. Its conclusion uses two definitions in [Agreement](../GMP/Locality/Agreement.lean).

* `Agree all t` compares two data structures at a fixed layout. Scalar leaves and sparse tables agree in full. Pair components are related separately. Dense tables have the same size, and rows agree recursively at the indices in the set `t`. The parameter `all` can expose every row of tables of specified element layouts.
* `Supported` takes one actual execution on input `x`. There is a finite set `s` of indices, of cardinality at most the number of `.load` events on this execution. For every superset `t` of `s` and every other input `y` related to `x` by `Agree all t`, the outputs are related by `Agree all t`, and the two entire event lists coincide.

The extension to every superset enables sequential composition. Obtain a set for the first computation and one for the second on the intermediate result of the original run. Use their union. The first computation now guarantees all coordinates that the second one will need. The sets need only be formed in the proof. The program receives neither a set nor a list of events. The proof also treats the case in which a loop stops early. Equal preceding data give identical decisions and preserve the trace of the branch taken.

If several arrays have a row numbered `i`, a single index in this set can protect that row in all of them. Thus the bound counts distinct index values. No inference about the addresses of individual loads can be made from an event list alone.

## Two consequences for external arrays

[Locality.equality](../GMP/Locality/Vector.lean) treats a program taking two arrays with the same element layout and returning a Boolean. Suppose it decides equality whenever the lengths match and there are at least two possible element values. Then on every pair `(x,x)` its trace contains at least `x.size` loads. Otherwise some position lies outside the finite set. Changing just that entry in the second array leaves the bit unchanged, contradicting correctness. This argument also works if the program uses arithmetic on unbounded indices.

[Locality.physical](../GMP/Locality/Endpoint.lean) specializes the general lemma to the external graph layout. Expose all Boolean-array rows and leave natural-number-array rows subject to the finite set. We now have literal equality of the entire output mask and physical event list under simultaneous changes to any number of input entries outside a set of at most one position per load. Both input arrays may be arbitrary arrays of the same length.


[Locality.gather](../GMP/Locality/Permutation.lean) treats a map assigning a source index to each destination in an output array. Distinct source indices used at a different destination each cost at least one load. To see this, extend the support by just the destination index. The output row at that index must now agree. If its different source index was outside the original support, a single edit there changes that output row, a contradiction. This covers permutations and also repeated copies of the same source. The proof makes all proper sublayouts of the element visible, so rows may themselves contain arrays.

[Trials.active](../GMP/Locality/Active.lean) specializes the argument to the sequence of four stopping tests. It preserves every tested flag and tentative mask, including a mask discarded after an unsuccessful trial. It also preserves the entire trace of executed checks, whether the sequence stops early or reaches its continuation. The event list in this auxiliary history is proved equal to the actual dispatch prefix.

## Graphic inputs that force every position

[Locality.necessary](../GMP/Locality/Change.lean) concerns the problem alone. Take a graph in which all pairs together form a forest. Its unique maximum label set is the full set. At any one of the `4*m` positions replace that endpoint by the other endpoint of the same edge. This makes a loop, so the full set is infeasible. A solver correct at the fixed dimensions must change its answer for each of these replacements. [Locality.required_exec](../GMP/Locality/Graph.lean) combines the two results. Every solver with the declared layout and correctness at those dimensions incurs at least `4*m` scalar loads on that graph.

This bound applies already to the first test of the actual solver. [Locality.forest_front](../GMP/Locality/Forest.lean) proves by induction that after the first `i` greedy offers exactly the last `i` labels have been accepted. [Locality.forest_loads](../GMP/Locality/Stopping.lean) embeds this test in an auxiliary typed checker whose final exhaustive cutoff is the fixed input size `m`. This supplies correctness for all the one-entry changes at those dimensions. The forest itself succeeds immediately, so no later tests or fallback are charged. The only charges after the test are an assignment and a guard, neither a load. The choice of cutoff occurs solely in this proof, with no restriction on `m` in the conclusion.

## The actual screened solver

[First.compiled](../GMP/Locality/First.lean) follows the explicit scan at the head of `Screen.compile p`, for every continuation `p`. Each iteration fetches two consecutive endpoint pairs and leaves the original input intact. The event blocks for the loads, index arithmetic and associated assignments form an ordered sublist of the entire trace. [Locality.profile](../GMP/Locality/Solution.lean) applies this fact to the witness in `Screen.Guaranteed`. It combines the original upper bound, correctness, unique physical execution, the ordered sublist and the lower bound of `4*m` loads on **all** valid inputs. On forest inputs it also supplies every single-position sensitivity witness.

The last two claims about the screened solver do not posit an additional layout derivation for its continuation. The argument uses the fixed initial scan and the mathematical effect of a changed endpoint. The general locality theorem for arbitrary code explicitly includes its layout premise. Bounds on the sizes of actual indices used in the construction are a separate question. See [Indices](Indices.md) for those bounds.

## Stopping before an arbitrary continuation

[Prefix.observed](../GMP/Locality/Prefix.lean) applies the support argument when a prefix answers without entering its continuation. The continuation itself needs no layout certificate. To see why, fix a successful observation `z`. In the proof only, attach a typed fallback preceded by `z.2.length + 1` assignment steps. Each step retains the input. A successful observation has identical output and trace for every continuation, so the support lemma applies to this particular replacement with exactly the observed number of loads. Every completion sharing that support has the same log when run with the replacement. A miss on an input in the observer's domain would pay for more assignments than fit in the entire log. Thus every completion in that domain sharing the protected positions has the same successful observation and physical execution, simultaneously for every choice of continuation. For the compact and adaptive observers this statement concerns valid graphs at the given dimensions.

This construction changes no step in the observed run. In particular the trace length is a parameter of a mathematical proof. No program under test can inspect the trace or generate a second program from it.

## How many endpoint positions fix an answer?

Take an output set $J$ of $q$ labels. Suppose every completion of the input off a set of fixed endpoint positions $S$ keeps $J$ feasible. [Keeps.covers](../GMP/Locality/Selected.lean) shows that all four positions of every label in $J$ belong to $S$. A single free position could be made equal to its edge partner, creating a loop. Thus correctness for feasibility alone forces at least $4q$ loads on this input in any program satisfying the layout hypothesis.

To keep $J$ optimal as well, consider $q+1$ labels and retain just the edges whose **two** endpoint positions are fixed. If these edges contain a cycle, no completion can use all $q+1$ labels. The converse holds when $n\ge 2q+3$. If these fixed edges form a forest, extend it with one remaining edge at a time. Each has at most one prescribed endpoint. Until all $2q+2$ edges have been assigned, there is a choice for the second endpoint in a different component. This gives a legal completion beating $J$.

[Joining.extend](../GMP/Locality/Joining.lean) proves the one-edge step without any representation of paths. Begin with one color per vertex and merge the colors of the two ends of each existing edge. At most one color vanishes at each merge, so at least two remain. Choose an endpoint with a color different from the prescribed one. To check the resulting forest, take a test subset containing the new edge. If the subset also contains old edges, choose a nonempty class of old edges of one color. That class is a forest with at least two leaves. Edges of other colors touch neither leaf, and the new edge can touch at most one. The class therefore supplies a leaf for the whole subset. The two-leaf fact follows by deleting a leaf edge. Its former leaf is absent from the smaller forest, so reinserting the deleted edge can destroy at most one of the smaller forest's two leaves. A single edge gives the base case.

In particular, when $n\ge 2q+3$, every unselected label must contribute at least one fully fixed edge. Otherwise the test with that label and all of $J$ would give a completion beating $J$. This raises the bound to $4q+2(m-q)=2m+2q$. When $n\le 2q+2$, a forest cannot contain $2q+2$ edges, so fixing the selected positions already suffices.

## Two extremes

The bound $2m+2q$ can be attained as a certificate size. Give the $q$ selected labels disjoint two-edge paths and prescribe one loop on every other label. These $m+q$ fully specified edges fix a unique optimum, independently of all remaining coordinates.

At the same optimum size one can need all $4m$ positions. For $n\ge 2q+3$, use a star with $2q$ distinct leaves for the selected edges. Give each unselected label two parallel copies of the edge from the center to one more leaf. Any one occurrence of that edge can be added to the star. To block a set consisting of all selected labels and one such extra label, both copies must therefore be fully fixed. This includes the case $q=0$. These are statements about the size of certificates and do not assert a matching time bound for finding a suitable certificate.

### Charging repeated proposals

The [charge for all attempted masks](../GMP/Locality/Candidates.lean) counts a label again if a later test proposes it again. For a trial considered in isolation, the previous support lemma applies to the candidate mask even when the test rejects. Its proposed set is feasible at the given dimensions. A single-position change making a selected edge a loop must therefore affect that trial. Each executed test starts afresh on the original endpoint array, so the four loads per proposed label can be summed over the executed tests. `Trials.candidates` proves the resulting bound on the load count in the actual prefix of `Shortcut.probe`. If the enumeration threshold fails, the last trial proposes the empty set.

### The guarded sparse library

The same finite-position argument applies to [the guarded physical relation](../GMP/Locality/Guarded.lean). This takes a separate proof. Replacing a sparse probe that is out of range can shorten its trace and remove loads. [GuardTerms](../GMP/Locality/GuardTerms.lean) and [GuardCode](../GMP/Locality/GuardCode.lean) construct a support directly for the validated log, using the exact sparse kernels and the ordinary rules for the remaining operations. The theorems `Guarded.physical`, `Guarded.equality` and `Guarded.selected` use the actual load count of `Code.Safe`. They carry the same explicit layout hypotheses as the corresponding results for `Code.Executes`.

## What is certified on the actual input?

[`pins_criterion`](../GMP/Locality/Inputs.lean#L67) gives both directions for sets of addresses in the original flat array. It is enough to fix both edges of every selected pair and, whenever there is room for another pair, a cycle in each set of $q+1$ labels. [Completing partial edge data](../GMP/Locality/Complete.lean) proves the converse. Deleting the lone prescribed end of each half-specified edge still gives a certificate. Thus [a shortest certificate has even cardinality](../GMP/Locality/Cardinality.lean).

[`optimum_exec`](../GMP/Locality/Bounds.lean#L15) and [`optimum_safe`](../GMP/Locality/Bounds.lean#L29) use the loads in the actual execution under each set of sparse rules. Both require the layout derivation and optimality at the specified dimensions. [The compact and adaptive bounds](../GMP/Locality/Bounds.lean#L54) apply to every successful observation with no assumption on the continuation.

The lower and upper extremes occur for [the same $n,m,q$ and even the same selected set](../GMP/Locality/AttainArray.lean#L67). This includes the boundary cases $q=0$, $q=m$ and $m=0$. The proof uses $n=3m+3$ to accommodate both constructions. The estimates refer to certifying the specified optimal mask. A different optimum of the same graph can require a different certificate.

For the program of the main theorem, [`GMP.sensitive`](../GMP.lean#L129) combines full correctness and the scalar time bound with a separate lower bound obtained from [the actual first pass](../GMP/Locality/First.lean). This proof uses the ordered subsequence of charged instructions without a layout premise on the rest of the solver.
