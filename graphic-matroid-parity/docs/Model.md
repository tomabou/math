# One procedure, one answer and one operation count

The proof uses high-level pseudocode with exact arithmetic, comparisons and arrays. A program can branch, loop and pass owned tables to subroutines. The theorem concerns this abstract cost. It does not attempt to model a register file, interpreter, memory allocator, instruction stream or machine word size.

## A short route through the statement

1. Read [`GMP.main`](../GMP.lean#L70) and the [raw statement](../GMP/Solver/Main.lean#L19). The quantifier order is $\exists P\,\exists C\ge0\,\forall n,m,a$. The procedure has type [`GraphicCode`](../GMP/Solver/Scalar.lean#L15). It takes just `(n,a) : ℕ × Array ℕ`. Each pair accounts for four entries of $a$. The [validity condition](../GMP/Solver/Endpoints.lean) checks the size and endpoint ranges in the specification. The procedure receives neither $m$ nor the proof of validity. Its scalar evaluation returns an `Array Bool` and a finite list of primitive events.
2. [`main_iff`](../GMP/Solver/Main.lean#L32) transports that conclusion to [an equivalent statement](../GMP/Solver/Scalar.lean#L17) for multigraphs. The [encoding round trip](../GMP/Solver/Endpoints.lean) and the [proof about cycles](../GMP/Cycles.lean#L161) connect the two specifications. The latter treats edge occurrences as distinct even when their endpoints coincide.
3. Intermediate bounds use a fixed record as the unit for an array access. [`Routine`](../GMP/Time/Checked.lean#L123) contains a function `run` and a proof that the *entire function* is [`Checked`](../GMP/Time/Checked.lean#L64). The pair `(answer, count)` returned by `run` is the object used in [`Meets`](../GMP/Goal.lean). The specification has no extra cost argument supplied by an analyst.
4. [`Execution.checked_iff`](../GMP/Execution/Erase.lean#L102) gives an equivalent formulation. There is one finite [`Procedure`](../GMP/Execution/Procedure.lean#L20) whose record evaluation on every input returns the same answer and a list of exactly that count of events. This syntax contains no free numerical cost annotations. [Compilation](../GMP/Execution/Compile.lean) goes from a derivation to a procedure. [Soundness](../GMP/Execution/Erase.lean#L47) goes in the other direction.
5. [`Code.realize`](../GMP/Execution/Scalar.lean#L19) gives each such procedure a finite [code tree](../GMP/Execution/Code.lean#L22) whose formats and tuple operations are stored explicitly. [`Code.scalar_spec`](../GMP/Execution/Scalar.lean#L129) bounds the cost of reading or writing each scalar separately. The [independent statement](../scripts/Statement.lean) displays the equality of results and the bounds on both costs for a single procedure on every raw input. Optimality and the time bound in terms of $n,m$ concern all valid arrays.
6. [`Screen.compile`](../GMP/Screen/Dispatch.lean#L25) combines a direct scalar scan with the preceding solver as continuation. [`execution`](../GMP/Screen/Dispatch.lean#L42) proves that the continuation's trace, when needed, follows all the events of the scan and dispatch. [`benefit`](../GMP/Screen/Verify.lean#L11) adds the two cost bounds. [`GMP.screened`](../GMP.lean#L64) and [`Screen.solve`](../GMP/Screen/Verify.lean#L65) give the public theorem. An [executable example](Screen.md) illustrates both branches.

In particular, the output mask has exactly $m$ entries. Decoding this mask and quantifying over competing solutions are part of the specification. The executable procedures assemble the mask themselves. The input provides no incidence matrix, pre-sorted list, search result, optimum or advice.

## Accounting rules

[`Run`](../GMP/Time/Program.lean) is useful for calculating costs by addition. A function returning a `Run` on its own carries no guarantee of implementability. The inductive rules above restrict every run used by the fast solver. An equality used for rewriting a checked function must preserve both projections.

[`Event` and `Log`](../GMP/Execution/Log.lean) express the same rules by lists. Erasure keeps the value and takes the list length. The list belongs to the semantics. The table below gives the rules for individual scalars. For records, apply the field expansion described below. The procedure cannot inspect the accumulated charge or use the list as a workspace. Evaluating the semantics with Lean itself may be expensive.

| Expression or control operation | Events |
| --- | --- |
| One [field operation or test](../GMP/Execution/Expression.lean) | One field addition, subtraction, multiplication, division or zero test. The solver uses $\mathbb F_2$. |
| One index operation | One addition, truncated subtraction, multiplication, integer quotient, remainder or comparison. A Boolean connective also costs one. |
| Read a scalar cell, write a scalar cell, read a length | One load or store per operation. Outside an array a read yields its supplied default and a write leaves the array unchanged. Guarding these total operations explicitly costs a bounded number of extra events per access. |
| Bind a result | Events of the first computation, one assignment and events of the continuation on the actual result. |
| Branch | Events for the test, one guard and events for the selected branch. |
| Repeat $r$ times | Body events at the visited states, $r$ increments and $r+1$ guards. |
| Exit on a flag | A guard for admission, body and flag test on each visit. Increment only when continuing. Charge the final failed admission when the bound is exhausted. |
| Initialize $r$ cells | $r$ writes, $r$ increments and $r+1$ guards, including one guard at $r=0$. |
| Start a new empty table | Assignment of a fresh name, increment of the name counter and a length store. |
| Append one cell | A length read, cell store, increment and length store. |
| Exchange an owned cell | A length read, comparison and guard, plus one load and one store on a hit. |

The natural-number conventions give $x/0=0$ and $x\bmod 0=x$. Field division at zero returns zero. A guard implements these conventions in constant time. Weights, when expressed by prices or levels, are manipulated by the scalar operations. This is an unweighted cardinality problem.

A loop bound must already be present as a [view](../GMP/Execution/Wiring.lean#L18). If it needs computation, the program must compute and pass it. Each [loop evaluator](../GMP/Execution/Loop.lean) recurses on a decreasing natural number. Procedures are finite expressions, and branches and subprocedures are subtrees. This gives a total deterministic evaluation on every input. The separate proofs about the solver's budgets show that the bounded execution reaches an optimum. Merely stopping on a bound would not give that conclusion.

### Reading the finite grammar

The [scalar expression grammar](../GMP/Execution/ScalarTerm.lean#L18) uses only [explicit projections and tuple operations](../GMP/Execution/Wiring.lean). It mentions no function supplied by the proof writer. The [program grammar](../GMP/Execution/Code.lean#L22) adds control flow, ownership transfers, allocation, updates and the sparse index interface. A loop body is a subtree with the iteration number and working tuple as its input. Both arms of a branch are subtrees. All constants have a scalar [format](../GMP/Execution/Records.lean). The field is fixed to $\mathbb F_2$ by the main theorem.

[`Code.eval`](../GMP/Execution/Code.lean#L54) is an ordinary recursive Lean definition. It runs a supplied syntax tree. The main theorem proves existence of a particular tree. Its proof does not extract a practical executable for that tree. The [tests of the interpreter](../Tests/Code.lean) evaluate explicit small programs in this same grammar.

The [initialization proof](Constants.md) removes every index literal above one, even inside fixed products. It gives an exact input-independent trace followed by the original events. [The stronger statement](../GMP/Constants/Solver.lean#L17) combines this transformation with the guards, initialization by appending rows, and the estimate for structural visits.

### An exact example

[`edgeAt` and `readPair`](../GMP/Reduction/Array/Input.lean#L49) read one original pair. For an edge, read the first endpoint, add one to the index, and read the second endpoint. These three operations and the three assignments give six events. For pair $p$, multiply $p$ by four, read an edge, add two to the base and read the next edge. With four outer assignments this costs $1+6+1+6+4=18$. [`readPair_eq`](../GMP/Reduction/Array/Input.lean#L65) proves the endpoints and the exact count in a single equality.

### An exact bound for a loop

[This small program](../Tests/Code.lean#L32) takes an array of triples $(i,b,v)$ and sums $v$ over the rows with $b$ true. The label $i$ is never used. The row read still has three scalar loads. If the array has $r$ rows and $s$ true flags, the result and cost [proved together for every array](../Tests/Code.lean#L91) are

$$
\left(\sum_{j:\,b_j}v_j,\quad 3+8r+s\right).
$$

The length read, its assignment and the last loop guard contribute three events. Each iteration adds an admission guard, three loads, a binding, the branch guard, the assignment of the new sum and the counter increment. Only a true flag adds an arithmetic event. For three rows with two true flags this costs 29 events. The fixed-record estimate counts one load per row and gives 23. The Lean file runs both evaluators on the same entries and checks the event lists for the one-row cases.

### Tuples and ownership

A [`Scalar`](../GMP/Time/Access.lean#L16) is a unit, index, flag, field element or fixed product of these. Structural operations on fixed tuples include projection, rearrangement, scalar copying and passing references. The finite procedure fixes every tuple width. Splitting a fixed product into separate scalar cells changes the asymptotic bound by a fixed factor. Inside a loop even a body consisting solely of rearrangements still pays for the loop.

[`View` and `Move`](../GMP/Time/Access.lean) serve different purposes. A view can access an argument in a read-only term. A move allows the old owner to pass its array into an update. The `save` rule can duplicate only a scalar. Tuple splitting acts on disjoint components. Thus a procedure may consult an array at many indices, paying for each access. To keep a separate mutable copy it must build one. An owned reference in a nested array is taken out by exchanging it for a replacement. It is outside the class of scalar duplicating reads. [The ownership example](../Tests/Owned.lean) checks successful and unsuccessful exchanges for buffers of arbitrary length and then changes the returned buffer.

The [ownership supplement](Ownership.md) follows the reference names through every code constructor. A read view may refer to a buffer twice. Only a scalar observation can enter the first part of an invocation that keeps the original state. A frame sets one component aside while the body consumes the other. The [name bound](../GMP/Ownership/Program.lean#L58) and equality of logs hold for every code tree. The [correspondence between names and nested values](../GMP/Ownership/Live.lean#L43) additionally requires a layout derivation for the tree under consideration. The [regression examples](../Tests/Ownership.lean) supply these derivations. This extra typing judgment is separate from the solver theorem.

The model gives arrays independent index spaces. For example, array number $a$ and cell $i$ can be addressed by $(a+i)(a+i+1)/2+i$. Even if one explicitly counts this calculation, the overhead per access is constant. Addresses and control overhead are high-level conventions. No complexity claim about Lean's runtime implementation of `Array.push` or reference counting is used.

The [address calculation](../Tests/Addresses.lean) can also be charged explicitly. Store the length at offset zero. For a record of width $w$, assign field $j<w$ of row $i$ the offset $r=wi+j+1$. Pairing the table number $a$ with $r$ as above keeps all old addresses fixed on append. Distinct fields, rows and table numbers give distinct addresses. The [program](../Tests/Addresses.lean#L112) forms the offset and the paired address in 17 events. Its intermediate arithmetic results are at most $(a+r+2)^2$. This is an optional charge for the implementation. The program cannot inspect the ownership annotations.

### Expanding every product access

The public theorem expands every fixed-record access. In the digit reduction of the paper, the chosen digit depth is $d=256\cdot32\cdot22=180224$. A walk at stage $j$ can contain $2^j$ occurrences. The [journal replay](../GMP/Queries/Marks/Drain.lean) uses a product of two records when it descends to the next stage. This explains why the constants in the proof can be very large. Every occurrence has its own scalar accesses in this convention.

A [format](../GMP/Execution/Records.lean) describes the finite product used at a particular instruction. Its leaves are indices, flags, units and field elements. An owned record can also include references. A dense array reference occupies one index and ownership moves with it. A [sparse descriptor](../GMP/Execution/Records.lean#L86) occupies three indices, the base of the reserved range, the capacity and the count of active entries. Keeping the descriptor in the working tuple makes all three available. Loading or storing a record that contains it pays for each index. The existence proofs for formats follow by induction on the original scalar and cell rules. The formats are stored as data in the code tree. Neither the evaluation nor the proof of existence of a tree for any fixed-record procedure requires classical choice.

The [scalar evaluation](../GMP/Execution/Code.lean#L54) visits each record field from left to right. A product access concatenates the event lists for its two factors. Initialization of $r$ records of width $u$ gives $ru$ stores, $r$ increments and $r+1$ guards. Appending costs $u+3$ events. An exchange that succeeds costs $2u+3$ and an invalid exchange costs three. Changing the interpretation of reads in the branch tests leaves the selected branches and the stopping indices unchanged.

The theorem [`GMP.Execution.Code.scalar_spec`](../GMP/Execution/Scalar.lean#L129) gives a positive integer $K$ for each finite procedure. On **every** input the two executions return the same result, and the new trace length is between the old length and $K$ times that length. The [comparison proof](../GMP/Execution/Factors.lean) carries this factor through both loop forms. The [solver theorem](../GMP/Solver/Scalar.lean) uses the scalar trace to measure the execution that returns the optimal mask. The constants may depend on the finite code and its record formats. They are fixed before either input dimension.

The proof also controls the order of the operations. [`Code.ordered`](../GMP/Execution/Scalar.lean#L138) matches each event in the record trace with a consecutive block of the scalar trace. A load maps to between one and $K$ loads and a store to between one and $K$ stores. Every other event maps to itself once. This is the inductive relation [`Expands`](../GMP/Execution/Factors.lean#L15). It is maintained through each iteration, including an early exit. Consequently [the record trace is a sublist](../GMP/Execution/Scalar.lean#L146) of the scalar trace. Deleting loads and stores from both gives equal lists, including all arithmetic, tests, assignments and guards. The length bound follows by adding the lengths of the blocks.

[Structural accounting](../GMP/Execution/Expansion.lean) bounds the number of visits to the program tree, including uncharged tuple rearrangements, by the size of the `Code.base` tree times one plus the fixed-record trace length. Each node's attached views and transfers have fixed size, so their costs can be included in the constant per node. This includes visits to a loop body with an empty event trace. [`GMP.overhead`](../GMP.lean#L92) includes all this work in the estimate. For a program of size $S$, let $V$ be this visit bound on a run and $L$ the number of scalar events. If $L\le C R$ for the input allowance $R\ge1$, the [proof](../GMP/Solver/Overhead.lean#L27) gives

$$
  L+q\le\bigl(C+(vS+e)(C+1)\bigr)R
   \qquad\text{whenever } q\le vV+eL .
$$

The program, return value and event list are fixed before the nonnegative integers $v,e,q$ are chosen. For example, take $v$ to cover the largest fixed tuple rearrangement in the code and $e$ to pay for address arithmetic at each cell access.

## Why sparse reservation is legitimate

[`Sparse.Models`](../GMP/Time/Reserve.lean#L47) relates the logical table to a capacity $N$, an active count $k$ and an ordinary array with at least $3N$ cells. Fresh reservations use exactly $3N$ cells. To reserve the range, calculate its span and initialize only the header. A fresh range need not be physically cleared. The invariant allows **any** initial contents. Writing zeros to a dense table still takes linear time.

The inverse position of key $i$ occupies $3i$, its value $3i+1$, and the key at dense position $j$ occupies $3j+2$. The first $k$ dense keys are distinct and each points back to its position. With $j$ read from $3i$, the key is present precisely when $j<k$ and cell $3j+2$ contains $i$. The logged check calculates $3j+2$ even for a stale $j\ge k$ and uses the default outside the array. Such a position cannot pass both tests unless the key has already been written. An explicit guard before this calculation would change the cost by only a fixed constant. Inserting a missing key uses position $k$, writes the inverse and reverse entries, and increments $k$. An update of an existing key leaves $k$ unchanged.

The [scalar implementation](../GMP/Structures/Raw.lean#L76) proves exact costs of 16 for the membership probe, 24 for the whole read and 34 for the in-range update body. The outer comparison and guard bring a write to 36 on a hit in the address range and two outside it. Reservation costs six events. The [physical operations](../GMP/Execution/Sparse.lean) have a fixed event list for each read and each update body. [`realizes_make`, `realizes_read` and `realizes_write`](../GMP/Execution/Table.lean) relate the logical operations to the physical backing store and preserve the event lists. A logical function-valued array in a specification therefore supplies no oracle for computation.

The proof also provides explicit code for each of the three operations. None of the bodies invokes a sparse operation.

The reservation trace consists of the multiplication $3N$ and its binding, the assignment saving the old base $b$, the addition $b+3N$ and its binding, and the assignment of zero to the count. The limit saved in [the reservation rule](../GMP/Time/Reserve.lean#L50) is the next free address $b+3N$. The capacity $N$ is already available and passes directly to the three-field descriptor $(b,N,0)$. The [header evaluation](../GMP/Execution/Header.lean#L34) proves equality of the entire result and trace for arbitrary $b,N$.

| Code | Scalar events |
| --- | --- |
| [`header`](../GMP/Execution/Header.lean#L22) | Two arithmetic operations and four assignments. The result contains the new first free address and the three descriptor fields. |
| [`readCells`](../GMP/Execution/Slots.lean#L40) | Validation and its binding cost 17. Computing the data address costs four. Loading and binding cost two. A guard selects the value or zero. |
| [`writeCells`](../GMP/Execution/Stores.lean#L62) | Two events check the range. A valid write also pays 17 for validation and binding, two for position selection and binding, ten for arithmetic and bindings and five for the three updates. |

[`Table.implement`](../GMP/Execution/Materialize.lean#L39) preserves the answers and the ordered events of every finite history. For any interval of $3N$ reserved cells one may start with arbitrary contents. [The numerical invariants](../GMP/Execution/Stale.lean) also bound the stale reverse offsets in terms of the old contents and writes. [Dirty storage](../Tests/Physical.lean), [a guarded reverse lookup](../Tests/Guarded.lean) and [moving a descriptor inside a record](../Tests/Header.lean) give concrete checks. The isolated change in [the reverse lookup](../Tests/Guarded.lean#L21) adds one guard and one assignment per validation. The [fully checked library](Safe.md) also checks the requested key and uses only zero and one as index literals. The main procedure uses the first convention.

A table may also own many sparse descriptors simultaneously. In [this check of disjoint slices](../Tests/Rack.lean#L32), a list of owners represents the ranges in use. Each range lies below the next free address and the ranges are pairwise disjoint. [Reservation](../Tests/Rack.lean#L47) adds a fresh range independent of its old contents. [An exchange](../Tests/Rack.lean#L67) permutes the owners, and an [edit](../Tests/Rack.lean#L97) leaves all ranges in place. The [event comparison](../Tests/Rack.lean#L148) proves that exchanging the logical array and exchanging only the three descriptor fields agree on the scalar events. On a hit these are a length read, comparison and guard followed by three reads and three writes. On a miss only the first three events occur.

### How the main theorem enforces those costs

The [main statement](../GMP/Solver/Main.lean#L19) uses a relation and a function on the same syntax tree. For **all** raw inputs $x$ and proposed results $z$ it requires

~~~lean
p.Executes x z ↔ p.eval x = z
~~~

Here $z$ includes the entire event list, so swapping two different operations can invalidate the judgment even if its total is unchanged. The [function](../GMP/Execution/Code.lean#L54) is useful for execution. The [relation](../GMP/Execution/Physical.lean#L51) specifies a sparse operation by the actual run of its implementation. Its rules never state a numerical charge for a sparse call.

* [Reservation](../GMP/Execution/Memory.lean#L26) uses the header program on the current base address and the requested capacity. The resulting descriptor must represent the returned table for **every** previous content of the range. The output includes the actual events of this header calculation.
* [Reading](../GMP/Execution/Memory.lean#L33) requires equality of the value and trace with the result of the cell program on every representation of the current table.
* [Writing](../GMP/Execution/Memory.lean#L37) requires the cell program to emit precisely the events claimed and its new backing to represent the resulting logical table, again for every old representation.

All three rules require a [check of the syntax](../GMP/Execution/Direct.lean) that excludes any internal sparse calls, including ones in unselected branches. The quantifiers on the backing store describe correctness of the representation. Each call runs on one existing store.

The universal condition would impose no restriction on an object with no representation. The [logical type](../GMP/Time/Reserve.lean#L41) requires zero beyond the capacity. Thus [every table has a representation](../GMP/Execution/Backing.lean#L30). To see this for a table of capacity $N$, take the active count to be $N$ and place $i,v_i,i$ in the three cells at $3i,3i+1,3i+2$ for $0\le i<N$. This construction proves existence. It is never used to initialize a table in the algorithm. In the other direction, the count, inverse positions, dense keys and values determine [at most one logical state](../GMP/Execution/Backing.lean#L60) for a given capacity.

It follows that each of the three rules has exactly one result. [Sequencing, branching and the two loops](../GMP/Execution/Steps.lean) concatenate the actual events of the subexecutions in order. A branch takes a premise only for the selected arm. Induction on the tree and remaining loop counts gives [the equivalence](../GMP/Execution/Physical.lean#L95) and [unique termination](../GMP/Execution/Physical.lean#L100) for any well-typed program. In particular this proof applies before any graph validity test or asymptotic inequality is used.

### A client with an independently specified trace

One [client](../Tests/RunTable.lean#L22) reserves a table of capacity $N$, writes $v$ at index $i$ and reads index $j$. The [derivation](../Tests/RunTable.lean#L48) gives $v$ if $i=j$ and $i<N$, and zero otherwise. It proves the full hand-written event list for arbitrary parameters. A write in range gives $6+1+36+1+24=68$ events, one outside gives $6+1+2+1+24=34$. The two additional assignments connect the three calls. For an in-range hit, the tests exclude a [wrong answer](../Tests/RunTable.lean#L81), [a smaller charge](../Tests/RunTable.lean#L85) and [an equally long trace with the first two events swapped](../Tests/RunTable.lean#L103). The [two-loop example](../Tests/RunTable.lean#L111) inserts a key and then overwrites it just before an early exit.

[Arbitrary sequences of requests](../Tests/Span.lean#L151) can also be supplied without their answers. The answers, logical final state and ordered events are determined before the concrete store is chosen. Each representation gives one final store. [Conversely](../Tests/Span.lean#L71), each actual history preserves capacity and length, leaves every cell beyond the reserved range unchanged and determines a unique logical state. The [exact span result](../Tests/Span.lean#L91) starts with the header and $3N$ dirty cells. The [charge formula](../Tests/Span.lean#L142) sums read and write costs, with reservation and the client's control flow counted separately.

## Initializing a dense array by append

The direct [fill rule](../GMP/Execution/Records.lean#L121) takes a length already in the working tuple. The loop costs $1+r(u+2)$ for $r$ records of width $u$. It does not separately charge for naming this array and saving the supplied length. The [alternative program](../GMP/Execution/Initialize.lean#L43) uses a fresh empty array and a counted loop. Issuing the name, advancing the counter, storing the zero length and binding the new array take four operations. Each iteration reads the length, writes $u$ fields, increments and stores the length, and pays for its own guard and loop increment. Add the final guard. The [exact count](../GMP/Execution/Initialize.lean#L73) satisfies

$$
 5+r(u+5)\le 5(1+r(u+2)).
$$

For an empty array the two counts are 1 and 5. With two rows of two fields they are 9 and 19. The [trace examples](../Tests/Initialize.lean) spell out the events of the translated fill and a subsequent read.

The [combined translation](../GMP/Execution/Append.lean#L24) also inserts all the tests below. [`explicit_noFill`](../GMP/Execution/Append.lean#L41) verifies that neither kind of direct fill occurs anywhere in the result, even in unvisited branches. [`explicit_spec`](../GMP/Execution/Append.lean#L51) proves a single factor of five for both transformations.

## Making the domain checks explicit

[`GMP.guarded`](../GMP.lean#L88) proves the [raw theorem with two additional requirements](../GMP/Solver/Guarded.lean#L17). The program must pass the [syntax check for fills](../GMP/Execution/Append.lean#L18) and satisfy [`Code.Defined`](../GMP/Execution/Domains.lean#L58) on **every** input. Only valid graphs have the optimality and time specification. The latter check also applies to malformed arrays.

A [scalar expression](../GMP/Execution/Domains.lean#L48) must use a nonzero divisor at each division or remainder and an in-range address at each ordinary read. The corresponding condition for a program also checks each ordinary write. An exchange contains its own comparison. A branch checks the test and whichever arm the execution takes. Both [loop predicates](../GMP/Execution/Domains.lean#L33) visit the same states as the program. In particular, the flag test terminates the check of a loop at the first actual exit.

The [translation of expressions](../GMP/Execution/GuardTerms.lean#L44) replaces division by zero and remainder by zero by the two specified values. Field division at zero computes zero by subtraction. No division on that arm takes place. For an array load the new length read, binding, comparison and guard cost four. An in-range record of width $u$ then costs $u$ scalar reads and an invalid one returns its fallback directly. The [translation of programs](../GMP/Execution/Protect.lean#L33) makes the corresponding checks for stores. It borrows a [read-only view](../GMP/Execution/Views.lean) of the array before the transfer and consumes the same owner whichever arm is taken.

The [composition proof](../GMP/Execution/GuardLoops.lean) uses $4+u\le 5u$ for $u\ge1$ and adds inequalities across the actual execution. The factor does not accumulate with nesting depth. [`Code.protect_spec`](../GMP/Execution/Protect.lean#L82) proves definedness, value equality and the factor-five bound. [Examples with full event lists](../Tests/Protection.lean) include an empty array, division at zero and a loop which tries one more write than the length of its array.

These checks also work within the implementation of each sparse operation. [`Table.implement_protected`](../GMP/Execution/GuardedTable.lean#L70) starts from arbitrarily dirty backing cells and preserves every returned value and the final representation, with at most five times the original charge for the whole sequence including reservation. The [syntax test](../Tests/Direct.lean) inspects all arms of both versions of each of the three routines. None invokes any sparse operation internally.

A [separate count](../Tests/TableCost.lean#L116) gives smaller bounds for these three routines. Reservation still takes six events. The [read](../Tests/TableCost.lean#L119) makes three accesses, so the original 24 events become at most $24+4\cdot3=36$. The [write](../Tests/TableCost.lean#L126) makes two reads and three writes on the in-range branch. At most $36+4\cdot5=56$ events suffice on that branch. Outside the range the original two events suffice.

The [fully checked implementation](Safe.md) validates the key and the slot before using them for address arithmetic. It uses only zero and one as index literals, even in the sparse routines. [Its execution theorem](../GMP/Bounded/Solver.lean#L17) includes a bound on the complete trace obtained from these calls.

## Sizes of numerical keys

There is no primitive that applies an arbitrary function to a table, compares two variable-length vectors, generates an uncharged lookup table, or raises a number to an input-dependent power in one step. Some examples of the size and cost arguments follow.

- [Length tests](../GMP/Outer/Params.lean) use multiplication chains with fixed exponents. Taking a 10,000th power tests a size condition on a count. [The timing guide](Timing.md) gives the associated integer inequalities.
- The [calendar calculation](../GMP/Audit/Calendar.lean#L61) bounds its six returned parameters by $(4n)^{704}$ and its own execution by $118+12w$ operations, where $w=\lceil\log_2(2n)\rceil$. There is a separate polynomial bound for the number of slots. These are deliberately generous bounds.
- For the [occurrence slots](../GMP/Queries/Levels/Slots.lean) one reduction step multiplies the address space by $2u_d+2$, where $u_0=0$ and $u_{i+1}=2+4u_i$. The [width bound](../GMP/Queries/Levels/Bits.lean#L20) is $2u_d+2\le 2^{2d+1}$. The [initialization](../GMP/Queries/Bridge/Open.lean#L27) uses $u_d=2(4^d-1)/3$ as a fixed coefficient. With $d=180224$ and at most $8192$ depths the implementation uses $h=704w+2952798212$. Even $2^h$ is bounded by a constant times $n^{704}$. This large constant counts available addresses. It encodes no graph data.
- For the recursive predecessor index the last [radix](../GMP/Time/Search/VEBRange.lean) is at most $(4N)^4$ for universe parameter $N>0$. The construction computes the radices by successive squaring. See [ordered search](Search.md).
- In the [short-list implementation](Near.md), digits describe a small local configuration. Their joint range and all preparation costs are bounded in the [scale analysis](../GMP/Near/Scale/Universal.lean). Global identifiers are kept separately. An item can be selected by an index only after the table has been populated.

The [numerical guide](Indices.md) describes further verified bounds, including the [intermediate words](../GMP/Audit/Arithmetic.lean) assembled at each position of the short-list lookup keys. These arguments explain why the solver's encodings require no enormous integer containing arbitrary input data. The arithmetic model places no syntactic word-size constraint on other programs. The theorem is an operation bound, with no assertion about the bit cost of a single multiplication.

## Extra checks for readers

[`Checked.zero_cost`](../GMP/Audit/Cost.lean#L40) and [`Independence.empty`](../GMP/Audit/Cost.lean#L566) show that if just one execution is free, the whole program is a fixed structural move on every input. The [support lemma](../GMP/Audit/Cost.lean#L548) additionally bounds the number of indices needed for the scalar answer and trace under any masking interpretation satisfying the stated laws. Its hidden-coordinate conclusion requires that the interpretation hide that coordinate. This auxiliary conditional lemma supplies no hypothesis to the main result.

The [verification script](../scripts/verify.py) separately checks the statement, module inventory, axioms, tests and kernel replay. The checked rules and the compilation theorem are mathematical definitions and proofs inside the Lean development. Their validity is independent of any observed test timings.
