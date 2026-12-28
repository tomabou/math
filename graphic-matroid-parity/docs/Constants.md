# Executing with only 0 and 1 as index literals

[`GMP.unit_literals`](../GMP.lean#L102) exhibits one solver that meets all the requirements of [the main theorem](../GMP/Solver/Main.lean#L19) and also has the following properties.

- Every index literal is 0 or 1. The field is $\mathbb F_2$.
- Ordinary array accesses are in range. Divisors are nonzero. These properties hold on every raw input.
- Dense arrays are built by starting empty and appending. There are no fill instructions even in unused branches.
- The bound allows any fixed additional cost per structural visit and per emitted scalar event.

The [statement](../GMP/Constants/Solver.lean#L17) quantifies over one program, then one coefficient, then the original dimensions and flat endpoint array. It covers malformed arguments for the domain and trace properties. Feasibility, optimality and the time estimate use the validity of the input.

## Which literals are counted

For a finite syntax tree $P$, write $K(P)$ for [`literals P`](../GMP/Constants/Syntax.lean#L65). It traverses the operands of all instructions, both arms of every branch, the loop bounds and bodies, and even the fields inside a literal product. No value in the graph is consulted. The list retains each index literal larger than one, in occurrence order. Thus $K(P)$ may contain repetitions.

There are no arrays or functions in literal values. A readable [format](../GMP/Execution/Records.lean#L19) can contain units, flags, indices, field elements and finite products of those types. A program using a constant array must construct it. The [sparse library](Model.md) has a separate implementation and cost proof for its fixed operations. The literal check concerns the syntax of the calling program.

## Initialization and the exact trace

If $K(P)=[k_1,\ldots,k_t]$, use a fixed tuple with one slot for each entry. The [initializer](../GMP/Constants/Prepare.lean#L61) receives the unit argument. The graph stays in a separate part of the state. Initialize the slots from last to first. Start each slot at zero. For each binary digit of $k_i$, from most to least significant, consume one assignment, double by addition, bind the result, then add the digit. The digit in the syntax is zero or one. Each slot also uses one connecting assignment.

Let $E_0(P)$ be [the resulting list followed by one assignment](../GMP/Constants/Rewrite.lean#L16) to enter the body. The [trace length](../GMP/Constants/Rewrite.lean#L18) is precisely

$$
A=1+\sum_{i=1}^{t}(4\,\operatorname{bits}(k_i)+1).
$$

A [view](../GMP/Constants/Read.lean#L49) reads the required scalar through a fixed path of tuple projections. The [transfer](../GMP/Constants/Move.lean) carries the tuple forward while preserving ownership of the other arguments. An [expression](../GMP/Constants/Term.lean) can borrow the tuple. Each control step in [the translated body](../GMP/Constants/Body.lean#L16) passes it to the actual successor state. In particular, [both forms of loop](../GMP/Constants/Iteration.lean) preserve the tuple, the counter values, the stopping point and the executed events.

[`Constants.runs`](../GMP/Constants/Rewrite.lean#L38) gives a new program $Q$ with $K(Q)=[]$. On every argument $x$ and for every proposed answer $y$ and event sequence $L$,

$$
 Q(x)\Downarrow(y,L)
 \iff \exists E,\ P(x)\Downarrow(y,E)\ \land\ L=E_0(P)\mathbin{+\!\!+} E.
$$

Here $+\!\!+$ denotes concatenation in order. The original list is exactly the suffix, including all calls to the sparse library. The program cannot read either list.

## Examples

[The small program](../Tests/Constants.lean#L57) subtracts 2 from 5. The tuple (5,2) uses $4(3+2)+2=22$ events to initialize. The following assignment and the subtraction give 24 in total. Evaluating the code in Lean checks the order of all events, the order of the two fields and the answer 3.

[The second test](../Tests/Constants.lean#L50) uses a coefficient from [the calendar hierarchy](Indices.md). It has 360,448 binary digits and is independent of the graph. The one-slot initialization has 1,441,793 scalar events, before the assignment to enter the body. The proof is by induction on the depth and does not construct a giant example by reduction. The separate [arithmetic evaluation of this coefficient](../GMP/Audit/Coefficient.lean#L63) exploits its recurrence and counts the final multiplication by a size parameter.

## A single solver with checked domains

Finish by [inserting guards and expanding all dense fills](../GMP/Execution/Append.lean#L51). [The syntax proof](../GMP/Constants/Guards.lean#L43) checks that these changes preserve $K(Q)=[]$. The guarded version has the same output and at most five times as many events. These additional checks can change their order. For the original coefficient $C$ and allowance $R\ge1$, the [combined bound](../GMP/Constants/Solver.lean#L33) is

$$
 5(A+CR)\le 5(A+C)R .
$$

Any additional [structural work](../GMP/Solver/Overhead.lean) uses the tree size of this final program, fixed independently of the input.

The restriction to small literals is a statement about the source of constants. The [bounds on graph-dependent indices](Indices.md) and [the costs of creating and processing the tables](Search.md) are separate arguments. The unit-cost result gives no bit complexity or practical memory guarantee.


The [fully checked version](Safe.md) applies the literal restriction to the sparse library too. The [position selection](../GMP/Bounded/Offsets.lean#L27) replaces an invalid candidate by zero before using it in any arithmetic. [The resulting solver](../GMP.lean#L106) pays for the checks in its own trace.
