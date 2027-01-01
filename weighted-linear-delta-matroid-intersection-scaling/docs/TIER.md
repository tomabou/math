# Checking the compressed band reader

The fixed reader is [`physicalReader`](../FastLDMI/Blocking/Pipe/Tier/LitePhysical.lean).
Its theorem `physicalReader_ok` proves the [`Available` contract](../FastLDMI/Blocking/Pipe/Tier/LiteService.lean).
The separate import [`FastLDMI.TierHandles`](../FastLDMI/TierHandles.lean) exposes how the same
answers and charges can be obtained with a partial diagonal cache, a numeric
service, and explicit handles for delayed columns.

To inspect the statement and its dependencies, build `+FastLDMI.TierHandles`
with Lake and check the following Lean commands.

```lean
import FastLDMI.TierHandles
open FastLDMI.Blocking.Tree.BandInput.Swift
#check tagged_exact
#check Face.Execution.unique
#print axioms tagged_exact
#print axioms Face.Execution.unique
#print axioms storage_exact
open FastLDMI.Blocking.Tree.Tier.Wide
#print axioms served_iff
#print axioms served_certified
```

## Observable input and output

[`Face`](../FastLDMI/Blocking/Pipe/Tier/LiteVisible.lean) contains the source,
live and ordinary sets, colors, input labels and a diagonal view. A
[`Face.Agrees`](../FastLDMI/Blocking/Pipe/Tier/LiteLocalFront.lean) proof checks
the diagonal only on pairs of ordinary indices in the same band. Off-band
slots can contain arbitrary values. The setup and the initial scalar
board use the zero matrix. The other input is a numeric service with the
current buffer and row and column ports.

[`Face.Execution`](../FastLDMI/Blocking/Pipe/Tier/HandleObserved.lean) returns two
results. One pairs the prefix decision, winner and coloring with the CPU
count. The other pairs the tables supplied by the numeric operations with
their cost. The theorem `Face.Execution.unique` proves determinism of both
pairs. [`tagged_exact`](../FastLDMI/Blocking/Pipe/Tier/HandleExact.lean) proves
existence and characterizes the entire graph on valid inputs. It requires
the usual size conditions, `Ready`, a valid service with the prescribed
buffer and aperture, and agreement of the diagonal. It identifies the
first result with the fixed reader and the second with
`Numeric.rounds s p.value.request`. It also gives the reader report,
including correctness of the ordered search, restoration, freshness,
request volume, and the upper bound on the CPU count.

[`storage_exact`](../FastLDMI/Blocking/Pipe/Tier/HandleStorage.lean) gives the
same characterization for storage shared by the writer and the decoder.
In this version pointer interpretation occurs only in the representation
predicate. The code in `ResidentStore.finish` consumes the supplied lists
directly.

[`served_iff`](../FastLDMI/Blocking/Pipe/Tier/HandlePeriod.lean) connects the
two results to the enclosing [period](../FastLDMI/Blocking/Pipe/Wide/Issue.lean).
The routine `receivedReply` combines the charge for entry, the CPU charge,
the charge for delivered numeric tables and the surrounding control steps.
It consumes each count once. On admissible arrivals, `served_certified`
gives existence, uniqueness and the [period certificate](../FastLDMI/Blocking/Pipe/Wide/Certified.lean),
including the separate bound on page activation.

## Where the work occurs

1. [`choosePrefix`](../FastLDMI/Blocking/Pipe/Tier/LiteTrialChain.lean)
   probes by bisection, then runs a final probe at the selected position.
   Each [probe](../FastLDMI/Blocking/Pipe/Tier/LiteTrialRun.lean) starts with
   a fresh cache, executes the scalar search with the numeric callbacks,
   and retains the inbox for its replay. [`Session`](../FastLDMI/Blocking/Pipe/Tier/LiteSession.lean)
   includes [replay and collection](../FastLDMI/Blocking/Pipe/Tier/LiteRecall.lean).
   [`Path.online`](../FastLDMI/Blocking/Pipe/Tier/LitePhysicalPath.lean)
   identifies the numeric count and tables for the specified provider.
2. Directory credits are local to the changing state. If the old and new
   credits are `x` and `y` and the amortized charge is `n`, the settled
   amount is `n+x-y`. [`Credit`](../FastLDMI/Blocking/Pipe/Tier/LiteCredit.lean)
   proves coverage before using subtraction, pays the concrete directory
   updates, and shows cancellation of intermediate credits under composition.
   The [sensor calculation](../FastLDMI/Blocking/Pipe/Tier/LiteFrontBill.lean)
   applies this to the scalar dispatch. The circuit builder uses the
   [direct recursive parser](../FastLDMI/Blocking/Pipe/Tier/CircuitDirect.lean).
3. [`Address`](../FastLDMI/Blocking/Pipe/Tier/HandleAddresses.lean) has a
   resident pointer and a delayed column index as its two cases. The maps
   in [`rebuild`](../FastLDMI/Blocking/Pipe/Tier/HandleRebuilder.lean) describe
   the representation of existing resident pointers in the input labels
   and the recorded strip. A constant function returning one tag represents
   a single handle. [`Translation`](../FastLDMI/Blocking/Pipe/Tier/HandleView.lean)
   changes how the rows denoted by these handles are interpreted.
   `rebuild_ok` identifies the full metered output of the direct parser
   after that interpretation. Its proof covers control decisions and costs.
4. [`Access.read`](../FastLDMI/Blocking/Pipe/Tier/HandleAccess.lean) dispatches
   on the tag during replay. The [decoder](../FastLDMI/Blocking/Pipe/Tier/HandleReadout.lean)
   supplies `Chord.delayed` for delayed handles. This performs a
   [buffer probe](../FastLDMI/Blocking/Pipe/Tier/ChordProbe.lean) using the
   requested row and column ports. A resident read includes the padding
   loop `zeros`, giving both cases the same clock. The
   [winning bid](../FastLDMI/Blocking/Pipe/Tier/HandleSelected.lean)
   retains its resident pointer. [`finish_eq`](../FastLDMI/Blocking/Pipe/Tier/HandleAssemble.lean)
   combines circuit construction and decoding, preserving the CPU charge.

## The records used at reset

[`paid_start`](../FastLDMI/Global/Concrete/Preparation.lean) concerns
`Station.trainStart`. The physical reader calls `Hardware.warmup`, where
cold rows initially hold zero handles. The additional import
[`FastLDMI.TierSeeds`](../FastLDMI/TierSeeds.lean) checks this path.

* [`Face.load`](../FastLDMI/Blocking/Pipe/Tier/PrimeSetup.lean) fills the row
  and label arrays, computes the masks and writes the per-stage records.
  `Face.load_eq` proves equality to the billed setup, including the cost.
* [`paid_warmup`](../FastLDMI/Blocking/Pipe/Tier/PrimeInstaller.lean) proves
  that [walking the masks and seed records](../FastLDMI/Blocking/Pipe/Tier/PrimeWake.lean)
  gives exactly the state and cost of the hardware reset.
  [`Cursor`](../FastLDMI/Blocking/Pipe/Tier/PrimeCursor.lean) consumes one
  mask and one seed at a time. The current record supplies the next live
  set. The stage reads its saved key, row and inverse arrays, uses the
  [listed bits](../FastLDMI/Blocking/Pipe/Tier/PrimeAddress.lean) for public
  names and gets the [four invoice lookups](../FastLDMI/Blocking/Pipe/Tier/PrimeConnect.lean)
  from the installed receipts. No online search for an inverse key occurs.
* [`Supplied.Run`](../FastLDMI/Blocking/Pipe/Tier/PrimeSearch.lean) uses the
  board's metered initial state for every probe and includes a fresh reset
  in the replay charge. [`paid_path_iff`](../FastLDMI/Blocking/Pipe/Tier/PrimeFront.lean)
  identifies this execution with the reader's original path for every
  valid backend.
* [`Face.Seeded`](../FastLDMI/Blocking/Pipe/Tier/PrimeExact.lean) builds the kit
  once. The search and circuit parser share its masks and row tables.
  The final CPU count includes the single installation charge.
  [`seeded_period_iff`](../FastLDMI/Blocking/Pipe/Tier/PrimePeriod.lean)
  transfers this implementation to the outer period with the same reply
  and total cost.

After building `+FastLDMI.TierSeeds`, the main checks are

```lean
import FastLDMI.TierSeeds
open FastLDMI.Blocking.Tree.BandInput.Swift FastLDMI.Blocking.Tree.Tier.Wide
#print axioms paid_warmup
#print axioms paid_path_iff
#print axioms Face.load_eq
#print axioms Face.Seeded.unique
#print axioms seeded_exact
#print axioms seeded_period_iff
#print axioms seeded_period_certified
```
