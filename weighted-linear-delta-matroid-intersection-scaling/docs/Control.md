# Scalar operands and control decisions

[ControlAudit.lean](../FastLDMI/ControlAudit.lean) collects additional results in
`FastLDMI.Steps.Arithmetic`. It is an independent import. The statements
cover the named control routines below. They do not assert a global
bit-complexity bound for arbitrary field arithmetic or replace the clock
in the public theorem.

## Numerical instruction stream

[Use](../FastLDMI/Execution/Control/Use.lean) attaches a list of natural
operands to a primitive event. Arithmetic events include the result.
Comparisons include the operands. Direct reads include the address.
[Cursor](../FastLDMI/Execution/Control/Cursor.lean) records the extent,
cursor, actual key and successor for forward and descending scans.
The lists are proof observations. The program cannot read them.

[Agreement](../FastLDMI/Execution/Control/Agreement.lean) proves that
`erase_sheet` recovers exactly the event list of the numerical
interpreter in [Numbers.md](Numbers.md), with length `p.time x`.
`Safe b p x` bounds every number in those observations by `b`.
`Safe.at_event` gives the corresponding original event. Handles,
Boolean flags and rule tags retain their atomic interpretation.
The following applications use these annotations.

| Procedure | Formal check | Bound |
| --- | --- | --- |
| Initial sizing, both margin searches and transfer | [`bound_by_input`](../FastLDMI/Execution/Control/Preparation.lean) and `erase_preparation` | `256 + 2^D n + 8192·301·(n+1)^3` with `n = 30000·LDMI.inputSize` |
| Look-ahead at an admissible level | [`growth_safe`](../FastLDMI/Execution/Control/Lookahead.lean) and `frame_test` | `(600·n)^D·n`, including each product before the comparison |
| Cap and retry arithmetic after an attempt | [`retry_safe`](../FastLDMI/Execution/Control/Retry.lean) | `8·n` assuming the incoming target is at most `M²`. The next target satisfies the same invariant. |
| Installed page dispatcher | [`installed`](../FastLDMI/Execution/Control/Installed.lean) | Live counts and retry operands at most internal size `n`. Initial and subsequent zone tests at most `40000000·(n+1)^3`. |
| Individual, single, dense and sparse selection | [`selection_on_pages`](../FastLDMI/Execution/Control/PageSelection.lean) | `8·(n+1)^2` after a physical sizes response with the installed lower controller |

The exponent `D` is fixed by the program before the input.
[Zone](../FastLDMI/Execution/Control/Zone.lean) follows doubling and
increment scans in place of a logarithm or a formula for the quotient.
[SizeTable](../FastLDMI/Execution/Control/SizeTable.lean) follows the
actual command into `Gliding.Stations.sizes` and the write to scratch
memory. Each returned value is zero or the cardinality of a subset of
the physical axis. This includes every slot visited by the eager
filter. [Colors](../FastLDMI/Execution/Control/Colors.lean) bounds both
color totals and their partial sums. `selection_on_pages` takes the
lower component of [Hardware.equipment](../FastLDMI/Global/Concrete/Machine.lean),
namely [Convoy.program](../FastLDMI/Window/Convoy/Program.lean). It allows
arbitrary previously stored scratch data.

## Finite matrix programs and schedules

[Products](../FastLDMI/Execution/Control/Products.lean),
[Seek](../FastLDMI/Execution/Control/Seek.lean) and
[Choose](../FastLDMI/Execution/Control/Choose.lean) give direct counted
runs of the three scalar routines in [MM.Bank](../FastLDMI/MM/Bank.lean).
`Calc.Agrees` equates both the value and the length of the annotated
record with the original result and operation count. The power loop
multiplies once per iteration. Each failed search test multiplies the
threshold and advances the index. With `0 < N`, inner dimension
`k ≤ N` and positive fixed precision `r`, every operand in the
choice fits in `2·r + N^(2·r)`.

[Radix](../FastLDMI/Execution/Control/Radix.lean) handles a different
case with variable recursion depth. If the stack uses base `q ≥ 2`
and fixed radix `d`, then `frame_power` gives
`d^j ≤ (q·(n+1))^d` for every level up through the height returned
by [Dimensions.build](../FastLDMI/MM/Stack.lean). This includes size zero.
The stack obtains lengths by multiplying stored lengths by fixed radices.

[Switch](../FastLDMI/Execution/Control/Switch.lean) expands the actual
`Combined.tested` decision into two counted loops and a scalar comparison.
It tests `G^40 ≤ n^7` using dimension inputs. The bound is `40+n^40`
when `0 < n` and `G ≤ n`.

Both schedule families use [calibration](../FastLDMI/Execution/Control/Calibrate.lean)
and [a grid search](../FastLDMI/Execution/Control/Locate.lean).
[ScaleRoom](../FastLDMI/Execution/Control/ScaleRoom.lean) bounds the
capacity by `(amplify r · (p+1))²`. Here `r` is the fixed kit depth,
`amplify r = 4^(12·r)·8·(12·r+1)`, and padding gives `p+1 = 64·n`
for positive `n`. The capacity includes both passes of the integral
root scan, the computed target, grid tests and every intermediate
width product.

* [`ordinary_quadratic`](../FastLDMI/Execution/Control/Ordinary.lean)
  bounds the ordinary schedule selection, nine dimension powers and
  epoch plan. `config_agrees` and `plan_agrees` give exact counts.
  [`powers_exact`](../FastLDMI/Execution/Control/Widths.lean) separates
  the internal power records from 77 surrounding operations.
* [`wide_quadratic`](../FastLDMI/Execution/Control/WideBound.lean)
  bounds the wide launch. [`wide_exact`](../FastLDMI/Execution/Control/WidePowers.lean)
  separates the twelve power records from 148 surrounding operations.
  [`wide_run_value` and `wide_run_cost`](../FastLDMI/Execution/Control/WideLaunch.lean)
  recover the original launch value and count, adding 168 operations
  to its recorded part. That 168 includes the 148.

These bounds refer to the recorded arithmetic. The explicit fixed
overheads retain their original charges and do not require any
additional data-dependent test.

## Terminal bids and support checks

[Trigger](../FastLDMI/Blocking/Pipe/Trigger.lean) proves the winning-prefix
property. The executable support check is in the first two stages of
[Hardware.wheels](../FastLDMI/Blocking/Pipe/Tier/LiteWheels.lean).
The following refinements make the row representation at that boundary explicit.

1. [`Trigger.scan_exact`](../FastLDMI/Execution/Control/Presence.lean)
   proves one zero test per listed address, including entries after
   the first nonzero value. [`Trigger.store_exact`](../FastLDMI/Execution/Control/Pack.lean)
   replaces the computations of support flags in `Row.pack`, preserving
   the row and the count. Page padding uses `load_fits`.
2. [`Trigger.issue_exact`](../FastLDMI/Execution/Control/Bid.lean)
   issues two immutable row handles on the bid's original charge.
   [`Trigger.pages_exact`](../FastLDMI/Execution/Control/Reports.lean)
   reads exactly one flag per requested page. Its inputs are a flag
   table and a length. `reportRun` combines this result with the source bit.
3. [`Trigger.poll_exact`](../FastLDMI/Execution/Control/Offer.lean)
   uses those stored flags to recover the original poll, including its
   stamp and serial update. [Wire](../FastLDMI/Execution/Control/Wire.lean)
   proves equality for the sending poll, receiving transfer and opening
   poll at the concrete hardware adapters. `Trigger.trial` identifies
   its result with the original `openPair` response.

## Branch inputs in the source

A source inspection of the dispatcher and the matrix and tier controls
found no direct branch on the elapsed time returned by a subroutine.
[`Engine.next_eq`](../FastLDMI/Numeric/Dispatch/StageExec.lean)
expresses the dispatch decision entirely through live counts and the
window. [`Zone.paid`](../FastLDMI/Blocking/Pipe/Scalar/World.lean) is a
restricted matrix. The test in [`spawn`](../FastLDMI/Blocking/Pipe/Tier/LiteSpawn.lean)
compares one of its entries with zero.
[`Latch.paid`](../FastLDMI/Blocking/Pipe/Tier/Latch.lean) is a table of
Boolean flags. [`probeBoard`](../FastLDMI/Blocking/Pipe/Tier/LiteBoardProbe.lean)
does supply a loop limit. It computes
[`guard`](../FastLDMI/Blocking/Pipe/Scalar/Allowance.lean) from the depth,
budget and limit before starting the run. This source review is
separate from the local Lean equalities above.

## Optional index division

The primary clock charges index quotient and remainder as scalar
operations. [Divider](../FastLDMI/Execution/Control/Divider.lean) gives an
alternative with a **separate** operation count. It doubles the divisor
on descent and determines one quotient digit at a time on return.
For inputs `x,d` it uses at most `8+20·(x.log2+1)` events. The
largest annotated operand is at most `max d (2·x+1)`. The zero-divisor
case follows Lean's total convention and returns `(0,x)`.
[Division](../FastLDMI/Execution/Control/Division.lean) proves the returned
pair and cost. [Digits](../FastLDMI/Execution/Control/Digits.lean) proves
the operand bound and that all events are scalar loads, stores,
literals, arithmetic, comparisons, branches or jumps.

[`Index.Refines`](../FastLDMI/Execution/Control/Refine.lean)
specializes the bound to a common size. [Radix](../FastLDMI/Execution/Control/Radix.lean)
covers the stack descent and high and low matrix digits.
[Addresses](../FastLDMI/Execution/Control/Addresses.lean) covers mosaic,
row-chunk and panel addressing. [LiteIndex](../FastLDMI/Execution/Control/LiteIndex.lean)
gives exactly the sparse-reader band and page offset from the rank.
These local substitutions leave the choice of arithmetic model in the main
theorem unchanged. No revised end-to-end clock using this optional
subroutine is claimed.

## Checking the results

Import [`FastLDMI.ControlAudit`](../FastLDMI/ControlAudit.lean) for these
checks. The roots of the numerical and terminal proofs are included
directly in the import graph.

```lean
import FastLDMI.ControlAudit
open FastLDMI.Steps.Arithmetic
#print axioms erase_sheet
#print axioms sheet_length
#print axioms Safe.at_event
#print axioms bound_by_input
#print axioms erase_preparation
#print axioms frame_test
#print axioms growth_safe
#print axioms retry_safe
#print axioms cutoff_zone
#print axioms installed
#print axioms selection_on_pages
#print axioms power_agrees
#print axioms seek_agrees
#print axioms choose_agrees
#print axioms choose_within
#print axioms coarse_agrees
#print axioms coarse_within
#print axioms calibration_within
#print axioms config_agrees
#print axioms powers_exact
#print axioms plan_agrees
#print axioms ordinary_quadratic
#print axioms switch_agrees
#print axioms switch_within
#print axioms wide_exact
#print axioms wide_run_value
#print axioms wide_run_cost
#print axioms wide_quadratic
#print axioms Index.divide_value
#print axioms Index.divide_simple
#print axioms Index.divide_cost
#print axioms Index.divide_fits
#print axioms Index.frame_power
#print axioms Index.splitRadix
#print axioms Index.descent
#print axioms Index.tile
#print axioms Index.panel
#print axioms Index.chunk
#print axioms Index.page
#print axioms Trigger.scan_exact
#print axioms Trigger.pages_exact
#print axioms Trigger.report_exact
#print axioms Trigger.store_exact
#print axioms Trigger.send_wire
#print axioms Trigger.receive_wire
#print axioms Trigger.open_wire
#print axioms Trigger.trial
```
