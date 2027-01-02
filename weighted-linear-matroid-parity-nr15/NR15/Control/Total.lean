import NR15.Control.Price

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}

open Cost Real
def fuel (t : Stage F) := 16000*t.rows*logFactor t.rows
def idle (t : Stage F) := (t.rows:ℝ)

theorem limit_high {b : Counts} {l : List ℕ} {y : t.Snapshot}
    (u : High t.array.matrix t.charge t.first y b l) :
    b.area + b.special < fuel t := by
  obtain ⟨_,a,c⟩ := u.bounds t.bounds.2.1 t.full t.gap rfl t.vertices
  have x := Nat.le_mul_of_pos_left (logFactor t.rows) t.bounds.2.1
  have v := logFactor_pos t.rows
  change _ ≤ 15000 * t.rows * logFactor t.rows at a
  change _ ≤ 96 * logFactor t.rows at c
  unfold fuel
  linarith only [x,v,c,a,Nat.zero_le (b.added+b.removed)]

namespace Plan
variable (v : Plan)
theorem gross (t : Stage F) :
    v.factor t * t.rows * logFactor t.rows ≤ v.up t := by
  have a : (t.rows:ℝ) ≤ (t.rows:ℝ)^v.exponent := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ t.rows by exact_mod_cast t.bounds.2.1)
      (show 1 ≤ v.exponent by linarith [v.high])
  rw [up,oneScale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a
    (zero_le_one.trans (v.one t))) (by positivity)

theorem mass (t : Stage F) : (t.pairs:ℝ) * t.rows * logFactor t.rows ≤ v.up t :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (v.fac t) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans (v.gross t)

theorem overhead (t : Stage F) :
    (t.rows:ℝ) * t.rows * logFactor t.rows ≤ 2*v.up t := by
  have b : (t.rows:ℝ) ≤ 2*t.pairs := by
    have h := t.bounds.1
    exact_mod_cast show t.rows ≤ 2*t.pairs by unfold Stage.rows Stage.pairs;omega
  linarith only [mul_le_mul_of_nonneg_right b
    (show 0 ≤ (t.rows:ℝ)*logFactor t.rows by positivity),v.mass t]

theorem wait (t : Stage F) : (fuel t:ℝ) * idle t ≤ 32000 * v.up t := by
  unfold fuel idle;push_cast;linarith only [v.overhead t]

theorem room (t : Stage F) : 1 ≤ v.up t := by
  have p : (1:ℝ) ≤ t.pairs := by exact_mod_cast t.bounds.2.2.2.1
  have r : (1:ℝ) ≤ t.rows := by exact_mod_cast t.bounds.2.1
  have h : (1:ℝ) ≤ logFactor t.rows := by exact_mod_cast logFactor_pos _
  exact (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p r) h).trans (v.mass t)

theorem to_target (t : Stage F) :
    v.up t ≤ ((v.constant:ℝ)+1)*v.target t := by
  have z := Nat.cast_le (α:=ℝ) |>.mpr (logFactor_mono (Nat.le_add_left t.rows t.pairs))
  rw [up,oneScale,← show v.exponent = Cost.beta (v.stage+1)+v.loss from rfl]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left z (by positivity)) (zero_le_one.trans (v.one t))) ?_
  rw [factor,target,Digit.rate,pow_succ]
  exact le_of_eq (by ring)

def coeff := (v.constant+1) * Digit.scale v.exponent 6 (v.degree+1)
theorem display (t : Stage F) :
    v.up t ≤ (v.coeff:ℝ) * t.bill v.exponent (v.degree+1) := by
  have a := Digit.rate_le (v.degree+1) (show 0 ≤ v.exponent by linarith [v.high])
    t.bounds.2.2.1 t.bounds.2.2.2.2.1
  refine (v.to_target t).trans ?_
  rw [coeff,Nat.cast_mul,Nat.cast_add_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left a (by positivity)

end Plan


end NR15.Control
