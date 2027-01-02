import NR15.Flag.ReplayWords
/-! A uniform extension of the integer work estimate to arbitrary
positive matrix multiplication exponent loss. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h K L u a b v : ℕ} {δ T : ℝ}
    {ι : Type}


def slope (j r m l u v : ℕ) (P : ℝ) : ℝ :=
  ((j*r+m+1:ℕ):ℝ) + ((logFactor m+1:ℕ):ℝ) *
    (((m+labour r l*m:ℕ):ℝ)+ ((l+1:ℕ):ℝ)*P*((10*j*r+18*u*v:ℕ):ℝ))

theorem raised {p P : ℝ} (a : 1 ≤ P) (b : p ≤ P) :
    slope j r m l u v p ≤ P * (terms j r m l u v:ℝ) := by
  unfold slope terms
  have w := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (j*r+m+1)) a
  have h := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (m+labour r l*m)) a
  refine le_trans (b:=P*((j*r+m+1:ℕ):ℝ)+((logFactor m+1:ℕ):ℝ)*
    (P*((m+labour r l*m:ℕ):ℝ)+ ((l+1:ℕ):ℝ)*P*((10*j*r+18*u*v:ℕ):ℝ))) ?_ ?_
  · exact add_le_add w (mul_le_mul_of_nonneg_left
      (add_le_add h (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _))
  push_cast
  exact le_of_eq (by ring)

theorem Bound.price (s : Bound j r m l u v L K) (q : 0 < δ)
    (a : 0 < h) (b : min j r ≤ h*h) :
    slope j r m l u v (↑(min j r)^δ) ≤ fee δ h L K := by
  have e := power_ge q a
  refine (raised e (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr b) q.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.count) (by linarith only [e])).trans ?_
  unfold fee factor
  rw [Nat.cast_mul (L*L),Nat.cast_mul L,← mul_assoc,← mul_assoc]

end NR15.Flag.Aux.Replay

