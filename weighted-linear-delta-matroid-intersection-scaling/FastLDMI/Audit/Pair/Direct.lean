import FastLDMI.Audit.Pair.Balance
import FastLDMI.Blocking.Pipe.Tier.LiteBurstFit

/-! # The ordinary comparison bound holds for the full unadjusted charges -/

namespace FastLDMI
open LDMI Matrix
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset Micro Arms.Dag
open MM (Result)
open Control
noncomputable section
namespace Pairing

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
set_option maxHeartbeats 290000

variable {I X K D : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
  [Fintype I] [Fintype X]

open Flow Hardware
variable {P Q R : Type} {α : Cable I P} {β : Cable I Q}
variable {L W : ℕ} {p : Blocking.Route.Pipe.Spool.Driver I P Q R}
    {code : Flow.Controller L W p} {mat : I → I → K} {area : Domain I}
    {inbox : Station.Inbox I K} {dev : Chip I K α β}
    {recpt : Receipt I K D Q} {label : Receipt I K D β.Wire}
    {C E : Finset I} {s : R} {x : dev.State} {xs : List P} {ys : List α.Wire}

theorem raw_valid (h : Realizes area mat code dev) (c : Ticketing β recpt label)
    (v : Loaded area mat inbox C) (t : C ⊆ E) (a : h.valid C E s x)
    (b : α.bundle C xs ys) (n : ℕ) :
    let q := rawBurst L dev label inbox n E x ys
    q.value = (Hardware.runBurst L dev label inbox n E x ys).value ∧
    q.cost ≤ 128 * (Flow.pump L code recpt n E s xs).cost := by
  have f := Hardware.runBurst_ok h c v t a b n
  obtain ⟨e,d⟩ := raw_burst_paid L dev label inbox n E x ys
  exact ⟨e,Nat.le_of_add_le_add_right (d.trans f.price)⟩

/-- The inner registry operation is paid after restoring the previous
balance and reserving credit for the returned table. -/
theorem directory_paid {d : Arms.Dag.Order X} {q : Room d}
    (u : Lite.Registry q) (v : MM.Result (Lite.Directory X)) (p : v.value.Funded q) :
    (u.budget v p).value.table = v.value ∧
    v.cost + (u.budget v p).value.credit ≤ (u.budget v p).cost + u.credit ∧
    v.cost ≤ Credit.settled u.credit (u.budget v p).value.credit (u.budget v p).cost :=
  ⟨rfl,Lite.Registry.consumed u v p,Credit.prepaid u v p⟩

end Pairing
end
end FastLDMI
