import NR53.RoundsBounds
import NR53.AdaptAux
import NR53.AdaptField
import NR53.RoundsBox
import NR53.FirstInflate

/-! Geometric decrease of the actual live mask. A step that uses up the
last singletons counts as well. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F} {a b j : ℕ}
variable {t : Trial F}
open NR53.Interval hiding stages

section

def bits (a : ℕ) := if a = 0 then 0 else Nat.log 2 a+1

theorem bits_le (w : a ≤ b) : bits a ≤ bits b := by
  have h := Nat.log_mono_right (b:=2) w
  unfold bits
  split_ifs <;> omega

theorem bits_lt (p : 0 < b) (w : 2*a ≤ b) : bits a < bits b := by
  by_cases z : a = 0
  · simp [bits,z,p.ne']
  have h := Nat.log_mono_right (b:=2) (by omega : a*2 ≤ b)
  rw [Nat.log_mul_base (by decide) z] at h
  simp only [bits,ite_eq_right z,ite_eq_right p.ne']
  omega

variable (v : Service k δ d) (e : 0 < δ)
include v e

end

end NR53.Branched.Rounds
