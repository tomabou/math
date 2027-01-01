# Executions inside digit calls

[FastLDMI.CallTree](../FastLDMI/CallTree.lean) proves
`FastLDMI.integer_five_halves_transcript`. One finite setting works over all
fields and dimensions. On every skew input there is a unique pair consisting
of the result and the transcript. Erasing the transcript recovers exactly
`Program.Physical` at the same result and elapsed time. The theorem includes
`IntegerSpec`, the pointwise bound and the [itemized clock](../FastLDMI/Audit/CallTree/Itemized.lean).
The two search implementations are fixed in the statement.

`Global.Program.Transcript` has two ordered components. Its `calls` record
the initial reduction, the scaling driver with nested digit executions,
and the final decoding. Its `events` expand the storage operations and every
physical command of those digits. [Program.executes](../FastLDMI/Audit/CallTree/Physical.lean)
links both components through one execution relation. The log is evidence
about the run. Constructing and storing it is unnecessary for the algorithm.

## What a digit executes

[invocation_iff](../FastLDMI/Audit/CallTree/Invocation.lean) covers every argument of
`((storage.entries height).program engine).first` and `.next`. Both directions
preserve the exact answer and time. There is no condition on skew symmetry or
optimality in this equivalence.

1. A first call [constructs its initial seed](../FastLDMI/Audit/CallTree/Prepare.lean)
   using `Steps.runEntry`. A later call first invokes the forest reader on
   the prior raw page, then runs the carry expression on that result, the
   prior answer mask and the new digit weights. The mount call gets the
   tree and matrix returned by the expression together with the fee bundle.
2. [Digit](../FastLDMI/Audit/CallTree/Digit.lean) executes the initial alignment,
   the repeated window and stage loops, and their tests including the last
   live-count test. The [numerical programs](../FastLDMI/Audit/CallTree/Values.lean)
   run through `Steps.runProg`. Their returned values supply the next requests
   and control flow. The [old live count](../FastLDMI/Audit/CallTree/Precount.lean)
   is computed before search. The decision after search takes that scalar
   and the current page, so the earlier page can be overwritten during search.
   [Digit.replay](../FastLDMI/Audit/CallTree/Wire.lean) shows
   that successive command records agree on the entire tree and raw page.
3. [Child](../FastLDMI/Audit/CallTree/Child.lean) obtains the support mask from the
   terminal page. The last four operations read the right and left fields
   of the saved pair and write the two fields of the answer.

[Child.split_time](../FastLDMI/Audit/CallTree/Price.lean) gives the following exact
sum for the digit.

| Charge | First | Later |
| --- | --- | --- |
| Entry administration | 9 | 21 |
| Continuations, read and save references, final projection | 11 | 11 |
| Forest reader | 0 | Actual execution |
| Entry expression | Event count | Event count |
| Mount | Actual execution | Actual execution |
| Numerical computation | Event count | Event count |
| Physical commands | Sum of command times | Sum of command times |
| Answer reader | Actual execution | Actual execution |

These constants follow from the explicit [entry sequence](../FastLDMI/Audit/CallTree/Assembly.lean)
and the [exit sequence](../FastLDMI/Audit/CallTree/Price.lean). The numerical
event count includes the argument reads and writes, instruction dispatch
and receipt store at [each command](../FastLDMI/Audit/CallTree/Events.lean).
The [split_clock theorem](../FastLDMI/Audit/CallTree/Projection.lean) separates
this count from the physical command charges. The [whole-tape expansion](../FastLDMI/Audit/CallTree/Flatten.lean)
is exact even on a fragment of a transcript. For the compiled implementation,
[unique_calls](../FastLDMI/Audit/CallTree/Concrete.lean) makes that expansion unique.

## Inside the physical commands

[Plan](../FastLDMI/Audit/CallTree/Plan.lean) describes the syntax of an action.
It dispatches numerical code, branches on computed tags, decodes present
options and passes returned values to continuations. It records the actual
inputs, results and time of service invocations. [Plan.exact_iff](../FastLDMI/Audit/CallTree/PlanExact.lean)
proves equivalence for every action with such syntax.
[commandPlan](../FastLDMI/Audit/CallTree/Machine.lean) supplies the syntax for
every request constructor, including the optional upper rebuild, the
width variants and the different cases of a price change.
[Program.installs](../FastLDMI/Audit/CallTree/Selected.lean) uses the very
controller chosen by `Program.pages`, including after the hardware erasure
of proof-only fields.

[Transcript.Itemized](../FastLDMI/Audit/CallTree/Itemized.lean) splits the
clock into dimension setup, one continuation, the number of individual
operations, total `Pulse` time and total time in typed service calls. Each
entry of [the ledger](../FastLDMI/Audit/CallTree/Ledger.lean) belongs to just
one of the last three classes. The parent command time is erased when its
children are counted. `Transcript.journal_clock` proves agreement with the
[joint journal](DigitSteps.md).

* The [service list](../FastLDMI/Audit/CallTree/Services.lean) consists of
  forest extraction, rebuild, watch, batch, tail preparation, sizes, individual
  width, trial width, individual advance, high movement and low movement.
  There is at most one direct service invocation per numerical command plus
  one per carry. This bound counts invocations at the action boundary.
* The [calculation list](../FastLDMI/Audit/CallTree/Origins.lean) identifies
  all possible `Pulse` results there, including their clocks. It covers
  boot, local record operations, reset, restore, maximum, consumption and
  release. [The case proof](../FastLDMI/Audit/CallTree/Approved.lean) checks
  both branches of every conditional.

The expansion stops at these named `Pulse` computations and typed service
calls. Their own metered programs still supply their full charges. This
journal does not expand every internal matrix operation into a separate
event. The [model guide](MAIN.md) and [call audit](Calls.md) describe those
underlying programs.

## Setup-inclusive record

[Operational.compiled_detailed](../FastLDMI/Audit/CallTree/Operational.lean)
gives each setup-inclusive [operational run](../FastLDMI/Execution/Operational.lean)
one unique detailed transcript. This theorem works for every supplied
argument that has a run. `Operational.erase` recovers the exact outer tape
and the list of setup instructions. `Operational.stream` prefixes each
expanded execution with one piece per actual setup instruction.
`Detailed.events` proves that the cost of the original record is exactly
the sum over that stream. `Operational.detailed_iff` characterizes this
refinement by execution and erasure, so no duration or price bound is
needed to decide a transition.

## Recursive weighted calls

[Recursive.logger_iff](../FastLDMI/Audit/CallTree/Recursive.lean) expands the
history-producing weighted routine of [Global.Raw.Logged](../FastLDMI/Global/Raw/Logged.lean)
on every argument of a covered bank. A gauge calculation on the prior page
precedes each refinement, with its own charge and list operations. The
materialized answer includes the entire gauge history. `Recursive.logged`
transfers the recursive correctness and price guarantee to these unique
execution logs. This is a separate theorem about the recursive interface.
The top-level transcript retains a typed receipt at each service boundary.

```sh
lake build +FastLDMI.CallTree +FastLDMI.Audit.CallTree.Operational
```

```lean
import FastLDMI.CallTree
import FastLDMI.Audit.CallTree.Operational
open FastLDMI

#print axioms CallTree.invocation_iff
#print axioms CallTree.Digit.replay
#print axioms CallTree.Plan.exact_iff
#print axioms CallTree.Recursive.logged
#print axioms Global.Program.itemized
#print axioms Operational.compiled_detailed
#print axioms integer_five_halves_transcript
```
