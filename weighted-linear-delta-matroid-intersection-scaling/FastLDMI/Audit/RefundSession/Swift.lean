import FastLDMI.Audit.RefundSession.Online

/-! # Public consequence for simultaneous CPU and numeric responses -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power Lite.Hardware
open Lite.Direct Lite.Direct.Refund Lite.Direct.Refund.Sessions
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3400
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 320000
namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K} {c : Builder} {r : Decoder}
    {p : Result (Solution d D K)} {s : Numeric.Service d.capacity V W K}
    {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side} {a : Ready z y}
    {m : Result (List (Numeric.Table d.capacity K))}
    {j : Lite.Direct.Workspace (Label d)} {t u : Account (Label d)}

/-- The exact amount of forfeited credit for a real online run. It gives strict
    slack precisely when a single live table reaches the reset threshold and the
    interval exceeds one. Numeric charges are kept separately and unchanged. -/
theorem Online.refunds (cb : Builds c) (rd : Restores r) (j : Lite.Direct.Workspace (Label d))
    (k : Online c r z y s h short a p m) :
    let q := slotRoom h short
    ∃! t, FullReport c r z y s h short a p m j t ∧
      t.tables.length = 2*d.levels*(p.value.request.record.length+1) ∧
      ∀ b : Lite.Direct.Scratch (Label d),
        t.other + (t.tables.flatMap fun f => f.events q b).length + t.expired q = p.cost ∧
        t.work q b ≤ p.cost ∧
        (t.work q b < p.cost ↔ 1 < d.levels ∧ ∃ f ∈ t.tables, d.levels ≤ writes f.calls) := by
  obtain ⟨t,v⟩ := k.full j
  refine ⟨t,⟨v,v.tally.count,v.tally.compute⟩,?_⟩
  exact fun _ w => w.1.unique cb rd v

end BandInput.Swift
end
end FastLDMI.Blocking.Tree
