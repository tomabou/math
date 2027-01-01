import FastLDMI.Audit.RefundSession.Cost

/-! # The trials selected by the actual bisection decisions -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
open LDMI Finset Control Micro Arms.Dag Spool Flow Hardware
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 2800
set_option synthInstance.maxSize 2400

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
variable {I K D P Q : Type} [LinearOrder I] [Field K] [Fintype X]
  {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
  {r : Rig I K D α} {child : Rig I K D β} {tag : Receipt I K D β.Wire}
variable [Fintype I] [DecidableEq K] {w : Zone I X K} {rq : Room w.plan.slot}
  {L H : Finset I} {hs : List (Finset I)} {g : Pilot w rq hs}
  {A : I → I → K} {μ : List X} {p : Hardware.Backend I K D} {xs : List (Bid D I K)}
  {limit budget storage : ℕ}
open Station

variable {Y : Type} {r : Probe I K D Y} {t : ℕ → Account X} {k : ℕ}

def binary (r : Probe I K D Y) (t : ℕ → Account X) : ℕ → ℕ → ℕ → Account X
  | 0,_,_ => .empty X (test1+pass1+returnArgs 3)
  | n+1,lo,hi =>
    if lo < hi then
      let i := midpoint lo hi
      let ij := Conveyor.choose lo hi (r i).1.value.answer
      ((t i).add (binary r t n ij.1 ij.2)).offset searchStep
    else .empty X searchDone

theorem binary_ok (a : ∀ i, Tallies q (t i) (r i).1.cost k) (n lo hi : ℕ) :
    Tallies q (binary r t n lo hi)
      (bisection r n lo hi).1.cost (k*(bisection r n lo hi).1.value.record.length) := by
  induction n generalizing lo hi with
  | zero => simp only [binary,bisection,List.length_nil,Nat.mul_zero];exact Tallies.empty ..
  | succ n ih =>
    by_cases c : lo < hi
    · let i := midpoint lo hi
      let j := Conveyor.choose lo hi (r i).1.value.answer
      have h := ((a i).add (ih j.1 j.2)).offset searchStep
      simp only [binary,bisection,if_pos c,List.length_cons,Nat.mul_succ]
      exact h.move (by dsimp only [i,j];omega) (Nat.add_comm ..)
    simp only [binary,bisection,if_neg c,List.length_nil,Nat.mul_zero]
    exact Tallies.empty ..

/-- The selected position is queried once more after bisection.
The directory lifetimes are ordered chronologically, while the
original decision puts the final numeric ledger at its head. -/
def lastTrial (r : Probe I K D Y) (t : ℕ → Account X) (xs : List (Bid D I K)) :=
  let n := lengthRun xs
  let f := binary r t (n.value+1) 0 (n.value+1)
  let a := bisection r (n.value+1) 0 (n.value+1)
  (f.add (t a.1.value.position)).offset (searchSetup+n.cost)

theorem lastTrial_ok (a : ∀ i, Tallies q (t i) (r i).1.cost k) (xs : List (Bid D I K)) :
    Tallies q (lastTrial r t xs)
      (decision r xs).1.cost (k*(decision r xs).1.value.1.record.length) := by
  let n := lengthRun xs
  let i := (bisection r (n.value+1) 0 (n.value+1)).1.value.position
  have h := ((binary_ok a (n.value+1) 0 (n.value+1)).add (a i)).offset (searchSetup+n.cost)
  simp only [decision,lastTrial,List.length_cons,Nat.mul_succ]
  exact h.move (by dsimp only [n,i];omega) rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
