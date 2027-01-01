import FastLDMI.Audit.RefundSession.Public
import FastLDMI.Blocking.Pipe.Tier.LiteVisibleRun
import FastLDMI.Blocking.Pipe.Tier.LiteOnline

/-! # The exact audit uses the public scalar inputs of the numeric service -/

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

/-- Same probes on the public face. Only the public diagonal and public masks occur
    as scalar data, together with the numeric port and its responses. -/
def Face.DirectoryReport (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side)
    (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (x : Answer d D K) (b : Result (List p.port.Table))
    (j : Lite.Direct.Workspace (Label d)) (t : Account (Label d)) :=
  Sessions.Report j v.diag v.kit.value.names (v.pilot h short) p
    (Fuel.store d.capacity) d.trail v.labels x b t

variable {v : Face d D K}
    {p₀ : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity)}
    {x x' : Answer d D K} {b b' : Result (List p₀.port.Table)}

theorem Face.front_report (j : Lite.Direct.Workspace (Label d)) :
    v.Front h short p₀ x b ↔ ∃! t, v.DirectoryReport h short p₀ x b j t :=
  Sessions.report j

theorem Face.DirectoryReport.tally
    (r₀ : v.DirectoryReport h short p₀ x b j t) :
    Tallies (slotRoom h short) t x.cost (2*d.levels*(x.value.1.record.length+1)) := by
  have e : (Bank.rows v.ordinary d.side d.levels).length = d.levels := Bank.rows_length ..
  exact (Sessions.Report.tally r₀).move rfl (congrArg (fun k => 2*k*(x.value.1.record.length+1)) e)

end BandInput.Swift
end
end FastLDMI.Blocking.Tree
