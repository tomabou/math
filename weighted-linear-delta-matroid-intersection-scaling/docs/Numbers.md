# Executing the numerical programs

The numerical instruction set is [`Numeric.Machine.Code`](../FastLDMI/Numeric/Code/Core.lean).
Its type records a denotation and a static bound. The interpreter
[`Steps.runNumber`](../FastLDMI/Execution/Number/Interpreter.lean) inspects
the instructions and passes actual return values to their continuations.
Neither the bound nor the denotation supplies a runtime answer or a cost.
`Steps.runProg` handles the packaged syntax `Numeric.Machine.Prog`.

An [`Evaluation`](../FastLDMI/Execution/Steps/Events.lean) contains the result
and an ordered list of unit operations. The events describe the run. The
algorithm does not store this list to make decisions.
[`number_exact`](../FastLDMI/Execution/Number/Correct.lean) proves the value
equal to the denotation and the event count equal to `Code.time` by one
induction. `number_iff` gives both directions of the correspondence with
`Code.run`, and `number_bound` bounds the count by the static index.
[`number_dispatch_eq`](../FastLDMI/Execution/Number/Dispatch.lean) recovers
the dispatcher's value and clock without a caller charge.

## Instruction checks

* [Atom](../FastLDMI/Execution/Number/Atom.lean) implements every primitive
  with one event. Equality is restricted to finite indices, natural
  numbers, bits and rule tags. Reading one table cell or mask bit is a fetch.
* [Arrays](../FastLDMI/Execution/Number/Arrays.lean) uses the shared
  [cell writer](../FastLDMI/Execution/Steps/Array.lean). The finite interval
  contains each key once. Its length comes directly from the instruction.
  The affine coefficient field on `LDMI.Axis.fin` is unused here.
  The numerical code has its own bound, and the counter proofs below
  eliminate the axis entirely. The [mask view](../FastLDMI/Execution/Steps/Bitmap.lean)
  has exactly the bits written and the same events.
* [Forward](../FastLDMI/Execution/Number/Forward.lean) and
  [Backward](../FastLDMI/Execution/Number/Backward.lean) evaluate the
  initializer once. Each iteration uses the preceding accumulator. The
  descending cursor uses the reversed index, with list reversal confined
  to the proof. Both directions include the closing test on empty ranges.
* [Tree](../FastLDMI/Execution/Number/Tree.lean) runs the eight constituent
  calculations and writes their handles. Pairing, binding, sequencing,
  conditional choice and option elimination share the event combinators.

## Counters and stored bits

The walk over finite indices has a direct implementation with integer
counters. [Ascending](../FastLDMI/Execution/Number/Ascending.lean) increments
an address and tracks the remaining extent in the proof.
[Single](../FastLDMI/Execution/Number/Single.lean) implements this loop
with a single address checked against a fixed extent.
`numberForward_single` and `numberFill_single` prove the complete
result and trace identities for the one-counter implementation.
[Descending](../FastLDMI/Execution/Number/Descending.lean) starts at the
extent and takes the predecessor for each read. The identities
`numberForward_direct` and `numberBackward_direct` preserve the complete
event lists, so neither walk needs to materialize an address list or
reverse a list.

[Slots](../FastLDMI/Execution/Number/Slots.lean) runs the table writer with
the ascending counter. By `numberFill_view`, each completed table cell
has its value in the corresponding written slot, and both runs emit the
same events. The identity `numberMask_fetch` realizes a membership test
by one indexed read of the stored bit. The theorem `numberMask_slots`
ties every such read back to the slots and event list of the same
counter loop.

## From dimensions to the physical controller

The setup proof can be imported on its own with
`import FastLDMI.Execution.Number.Setup`. All names below live in
`FastLDMI.Steps` unless qualified.

1. [Sizing](../FastLDMI/Execution/Number/Sizing.lean) runs the public
   `Global.sizing` program on `(n,x,y)`. The result contains the label
   count, the row count and the size parameter. `sizing_exact` proves all
   three values and the exact event count. `sizing_bound` gives at most
   500 events. Two loads project the size parameter `N` in `size_exact`.
2. [Setup](../FastLDMI/Execution/Number/Setup.lean) passes the projected
   value to `runLimits` as both the extent and the argument of
   `Numeric.Dynamic.Margin.setup N D 300`. The general `limits_bound`
   allows any third parameter `C` and gives at most
   `1000 * (1 + D + C) * (N + 1)` events. The theorem
   `preparation_exact` matches the returned settings and number of events
   of `runPreparation` to the output and clock of
   [`Global.prepareDims`](../FastLDMI/Global/Join/Plan.lean).
   For positive `D`, `preparation_chosen` verifies the actual settings
   and `enterProgram_bound` proves a linear bound in `LDMI.inputSize`,
   including the transfer to the physical program.
3. [Trace](../FastLDMI/Execution/Number/Trace.lean) gives an independent
   description of the event order. By `preparation_trace` and
   `preparation_work`, the full prefix consists of sizing, two loads,
   a jump, the parameter program and a final jump. The latter is the
   additional unit in `enterProgram_exact`.
4. [Pages](../FastLDMI/Execution/Number/Pages.lean) passes the returned
   dimensions and settings into the actual program equipment and
   controller. `numberBackend` transports the label index of the storage
   and chart interfaces along an equality of types. `loadedPages_eq`
   verifies the entire backend for any correctly computed results.
5. [Physical](../FastLDMI/Execution/Number/Physical.lean) binds the shared
   sizing result once in `numberPhysical`. It feeds this result to both
   parameter selection and page construction. The field equality test
   comes from the given zero oracle. `numberPages_eq` recovers the
   original page family. `physical_number_iff` proves equivalence to
   `Global.Program.Physical` for every program, input, output and time.
6. [Integer](../FastLDMI/Execution/Number/Integer.lean) specializes the
   equivalence to `FastLDMI.Executes` in `executes_number_iff`. The
   theorem `number_five_halves` retains existence and uniqueness of the
   output and time, the integer specification and the full time bound.

The event interpreter here covers numerical code and the setup prefix.
The definitions from `runNumber` through `enterProgram` are computable
Lean definitions. The page and execution equalities concern the
mathematical interface of the original backend. The body continues
under the existing `Reduction.Exec` relation with its own charge.
Array access and mask membership use the unit-cost indexed
memory model. This accounting concerns arithmetic, comparisons and
machine operations. It gives no bit-complexity bound on Lean evaluation.

## Checking the results

Build the [aggregate module](../FastLDMI/NumberSteps.lean) from the project root.

```sh
lake build +FastLDMI.NumberSteps
```

The following checks display the dependencies of the main results.

```lean
import FastLDMI.NumberSteps
open FastLDMI.Steps
#print axioms numberForward_single
#print axioms numberFill_single
#print axioms numberForward_direct
#print axioms numberBackward_direct
#print axioms numberFill_view
#print axioms numberMask_fetch
#print axioms numberMask_slots
#print axioms number_exact
#print axioms number_iff
#print axioms number_bound
#print axioms number_dispatch_eq
#print axioms preparation_exact
#print axioms enterProgram_bound
#print axioms preparation_trace
#print axioms preparation_work
#print axioms numberPages_eq
#print axioms physical_number_iff
#print axioms executes_number_iff
#print axioms number_five_halves
```

## Digit-entry expressions

The separate [expression module](../FastLDMI/ExpressionSteps.lean) covers
[`Numeric.Entry.Code.Expr`](../FastLDMI/Numeric/Entry/Code/Expr.lean).
These expressions construct each fresh digit's tree, matrix and prices.
The interpreter [`Steps.runEntry`](../FastLDMI/Execution/Expression/Interpreter.lean)
evaluates instruction operands before use. A proof carried by `.correct`
only changes the specification. The [correctness proof](../FastLDMI/Execution/Expression/Correct.lean)
establishes `entry_exact`, `entry_iff` and `entry_bound` for every such
expression. They give value and event-count equality, equivalence with
the original run relation and the static bound respectively.

* [Primitive operations](../FastLDMI/Execution/Expression/Op.lean)
  use one event each. The general language includes total field division
  in Lean's sense and a primitive zero test. Both are absent from the
  two digit constructors, as verified below.
* [Equality](../FastLDMI/Execution/Expression/Keys.lean) follows the key
  shape. It compares two finite indices or examines tags and follows
  only a matching pair of arms. It ignores the expression's supplied
  equality procedure. [Address conversion](../FastLDMI/Execution/Expression/Tags.lean)
  compares the index to the first extent, subtracting this extent on
  the right arm.
* [Table construction](../FastLDMI/Execution/Expression/Tables.lean)
  fills each tagged segment and stores the two segment references.
  [Address](../FastLDMI/Execution/Expression/Address.lean) and
  [Scatter](../FastLDMI/Execution/Expression/Scatter.lean) give an equivalent
  implementation that deposits each result in one array indexed by
  the full key. Theorem `entry_write_once` counts one visit per key.
  [Cells](../FastLDMI/Execution/Expression/Cells.lean) identifies all
  contents and the entire event list, with `entryLoad_table` and
  `entryLoad_mask` reducing reads to a single fetch from those cells.
  This uses the same indexed-memory model for input table references.
* [Field reduction](../FastLDMI/Execution/Expression/Reduce.lean) uses
  one accumulator and admits an [address-counter implementation](../FastLDMI/Execution/Expression/SumCursor.lean)
  with exactly the same events. [Records](../FastLDMI/Execution/Expression/Records.lean)
  accounts for the eight tree fields and four initial-state fields.

### Field operations used at digit entry

The [syntactic test](../FastLDMI/Execution/Expression/Ring.lean) excludes
division and zero tests on field elements. The [tag](../FastLDMI/Execution/Expression/TagTrace.lean)
and [table](../FastLDMI/Execution/Expression/TableTrace.lean) proofs
propagate the restriction through branches and all visited cells.
The [trace theorem](../FastLDMI/Execution/Expression/Trace.lean)
`runEntry_ring` proves it for the complete run.
Both [actual programs](../FastLDMI/Execution/Expression/Programs.lean)
pass this test by reduction for arbitrary dimensions and fields.

Theorems [`first_entry` and `carry_entry`](../FastLDMI/Execution/Expression/Bound.lean)
show that each run returns the requested initial state, emits at most
`50000 * n^2` events when the width fits positive `n`, and emits
neither `.divide` nor `.zero`. The initial program also requires
positive `m`. These bounds cover construction of the entry.
The surrounding storage installation and previous-state release carry
their own charges in [the entry tasks](../FastLDMI/Numeric/Entry/Tasks.lean).

```sh
lake build +FastLDMI.ExpressionSteps
```

```lean
import FastLDMI.ExpressionSteps
open FastLDMI.Steps

#print axioms entry_exact
#print axioms entry_iff
#print axioms entry_bound
#print axioms entrySum_direct
#print axioms entryCells_view
#print axioms entry_write_once
#print axioms entryLoad_table
#print axioms entryLoad_mask
#print axioms runEntry_ring
#print axioms first_entry
#print axioms carry_entry
```
