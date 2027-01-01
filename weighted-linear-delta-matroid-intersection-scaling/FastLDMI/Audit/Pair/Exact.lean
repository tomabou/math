import FastLDMI.Audit.Pair.Direct

/-! # Exact conservation along a valid run -/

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

/-- If the controller and bundles correspond, there is no loss at a
natural-number subtraction. Every intermediate balance telescopes. -/
theorem raw_balance (h : Realizes area mat code dev)
    (v : Loaded area mat inbox C) (t : C ⊆ E) (a : h.valid C E s x)
    (b : α.bundle C xs ys) (n : ℕ) :
    let r := rawBurst L dev label inbox n E x ys
    let u := Hardware.runBurst L dev label inbox n E x ys
    r.cost + dev.bank x = u.cost + dev.bank u.value.state := by
  induction n using Nat.strong_induction_on generalizing E s x xs ys with
  | h n ih =>
    cases n with
    | zero => simp only [rawBurst,Hardware.runBurst,Delivery.stop]
    | succ n =>
      dsimp only
      cases j : p s with
      | need g =>
        have w := h.wait t v a j
        cases b with
        | nil =>
          rw [rawBurst.eq_def,Hardware.runBurst.eq_def]
          simp only [w,Delivery.stop]
        | @cons d m ds ms z zz =>
          obtain ⟨d',_,_,k⟩ := h.need t v a j z
          have r := ih n (Nat.lt_succ_self n) t d' zz
          have settled := Credit.settles k
          rw [rawBurst.eq_def,Hardware.runBurst.eq_def]
          simp only [w]
          omega
      | give e y =>
        obtain ⟨f,y',k,l,u,w⟩ := h.give t v a j
        have m := (e.price L E).1
        have q : n+1-e.bill.gas L E < n+1 := by omega
        have d := ih _ q (t.trans Finset.subset_union_left) u b
        have settled := Credit.settles w
        rw [rawBurst.eq_def,Hardware.runBurst.eq_def]
        simp only [k,checkout_eq,register_eq,← Cable.linked l,Delivery.post,Blocking.Route.Pipe.Spool.Bill.stock]
        omega

end Pairing
end
end FastLDMI
