import FastLDMI.Blocking.Pipe.Tree.Configure

/-! The clock target includes the full logarithmic decomposition potential. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Boarding
namespace Format
variable {N n p m r C k b a G L w t i j u v e s H : ℕ}
   {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}
   {K : Type} [Field K] [DecidableEq K] {ε ξ η σ τ : ℝ}

variable {z : Kit}

def amplify (r : ℕ) := 4^(12*r)*8*(12*r+1)

theorem target_low (h : 0 < r) (p : ℕ) :
    8*(p+1) ≤ target r p ∧ 2*(2*p + stake p) ≤ target r p := by
  have v : p+1 ≤ (initBase r p).value^(12*r) :=
    (Curve.coarse_final (by omega : 0 < 12*r) (Nat.succ_pos p)).2.1
  have l : p ≤ 2^(12*r*(initBase r p).value) := by
    rw [mul_comm,pow_mul]
    exact (Nat.le_succ _).trans (v.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  have e := Nat.log_mono_right (b:=2) l
  rw [Nat.log_pow (by decide)] at e
  have a := Nat.mul_le_mul_left p e
  unfold stake target
  ring_nf at a ⊢
  omega

theorem scale_pos (r p : ℕ) : 0 < scale r p := by
  unfold scale nextBase
  exact Nat.mul_pos (by decide) (Curve.coarse_spec ..).1

theorem target_high (h : 0 < r) (p : ℕ) :
    target r p ≤ 8*(p+1)*((12*r+1)*scale r p) := by
  have v : p+1 ≤ target r p := by have := (target_low h p).1;omega
  have u : target r p ≤ (nextBase r p).value^(12*r) :=
    (Curve.coarse_final (by omega : 0 < 12*r) ((Nat.succ_pos p).trans_le v)).2.1
  have e : (initBase r p).value ≤ (nextBase r p).value := by
    by_contra! k
    have t : 0 < (nextBase r p).value := (Curve.coarse_spec ..).1
    have y : 1 < (initBase r p).value := by omega
    have b := (Curve.coarse_spec (12*r) (p+1) (p+1)).2.2 y
    apply b.not_ge
    exact v.trans (u.trans (Nat.pow_le_pow_left
      (show (nextBase r p).value ≤ (initBase r p).value-1 by omega) _))
  have c := Nat.mul_le_mul_left (12*r) e
  have t : 0 < (nextBase r p).value := (Curve.coarse_spec ..).1
  refine Nat.mul_le_mul_left _ ?_
  unfold scale
  ring_nf at c ⊢
  omega

end Format

end
end FastLDMI.Blocking.Tree
