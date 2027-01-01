import FastLDMI.Audit.Pair.Burst

/-! # Endpoint inequality for every run, including a stop at zero fuel -/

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

omit [DecidableEq K] [Fintype I] in
/-- This comparison works even if the operation decreases its reported
time with truncated subtraction. Intermediate balances cancel. -/
theorem raw_burst_paid (L : ℕ) (u : Chip I K α β) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) (n : ℕ) (E : Finset I) (s : u.State) (xs : List α.Wire) :
    let r := rawBurst L u rec M n E s xs
    let t := Hardware.runBurst L u rec M n E s xs
    r.value = t.value ∧ r.cost + u.bank s ≤ t.cost + u.bank t.value.state := by
  induction n using Nat.strong_induction_on generalizing E s xs with
  | h n ih =>
    cases n with
    | zero => simp only [rawBurst,Hardware.runBurst,Delivery.stop,le_refl,and_self]
    | succ n =>
      dsimp only
      rw [rawBurst.eq_def,Hardware.runBurst.eq_def]
      dsimp only
      cases got : (u.poll M s).value.1 with
      | none =>
        cases xs with
        | nil => exact ⟨rfl,le_rfl⟩
        | cons x ys =>
          obtain ⟨v,h⟩ := ih n (Nat.lt_succ_self n) E (u.take M s x).value.1 ys
          refine ⟨v,?_⟩
          simp only [Credit.settled]
          omega
      | some pair =>
        obtain ⟨e,y⟩ := pair
        have lt : n+1-checkout L E e < n+1 := by
          simp only [checkout]; split_ifs <;> omega
        obtain ⟨v,h⟩ := ih _ lt (register E e.column) y xs
        refine ⟨congrArg (fun d => Delivery.post d rec E e) v,?_⟩
        simp only [Credit.settled,Delivery.post]
        omega

end Pairing
end
end FastLDMI
