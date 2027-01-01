import FastLDMI.TS2.Recursive.Trace

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

open Pulse (cell fmul fsub fneg finv ref bind_time bind_val ref_time ref_val
  fill fill_val fill_time test test_val test_time equal)
variable [DecidableEq K] {L : List (PairTable i K)}

def decoded (j : Fin (2*i)) : Pulse (Labels i) :=
  Pulse.branch (Pulse.lt j.val i) (P:=j.val < i) (by simp [Pulse.lt])
    (fun h => ref (inl ⟨j.val,h⟩))
    (fun h => Pulse.verified (Pulse.minus j.val i) (P:=fun k => k < i)
      (by simp only [Pulse.minus]; omega) fun k e => ref (inr ⟨k,e⟩))

theorem decoded_val (j : Fin (2*i)) : (decoded j).val = halves i j := by
  apply (halves i).symm.injective
  rw [Equiv.symm_apply_apply]
  unfold decoded
  by_cases h : j.val < i
  · rw [(Pulse.branch_yes h).1,ref_val]
    rfl
  rw [(Pulse.branch_no h).1,Pulse.verified_val,ref_val]
  apply Fin.ext
  change i + (j.val-i) = j.val
  omega

theorem decoded_time (j : Fin (2*i)) : (decoded j).time ≤ 13 := by
  unfold decoded
  by_cases h : j.val < i
  · rw [(Pulse.branch_yes h).2]
    change 3+3+1 ≤ 13
    decide
  rw [(Pulse.branch_no h).2,Pulse.verified_time]
  exact le_rfl

abbrev Header (i : ℕ) := Axes (Fin (2*i)) (Fin i)

def split (x : Header i) : Pulse (Labels i ⊕ Labels i) :=
  Pulse.view x (fun i => do let s ← decoded i; ref (inl s)) (fun j => ref (inr j))

theorem split_val (x : Header i) : (split x).val = Initial.relabel (halves i) x := by
  rcases x with i|j
  · change inl (decoded i).val = inl (halves _ i)
    rw [decoded_val]
  rfl

theorem split_time (x : Header i) : (split x).time ≤ 18 := by
  rcases x with i|j
  · change 3+((decoded i).time+1+1) ≤ 18
    have := decoded_time i; omega
  change 3 + 1 ≤ 18
  decide

end Recursive

end
end FastLDMI.TS2
