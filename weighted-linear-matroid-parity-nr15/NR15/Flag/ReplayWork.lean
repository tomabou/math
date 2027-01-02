import NR15.Flag.CrossBill
/-! A common work bound for the two synchronized paths. In
particular the epsilon loss depends only on the depth allowance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h K L u a b v : ℕ} {δ T : ℝ}
    {ι : Type}

def power (δ : ℝ) (h : ℕ) : ℝ := ((h*h:ℕ):ℝ)^δ
def factor (δ : ℝ) (h L : ℕ) : ℝ := power δ h * (L:ℝ) * L
def fee (δ : ℝ) (h L K : ℕ) : ℝ := factor δ h L * (64*K : ℕ)

theorem power_ge (q : 0 < δ) (h₀ : 0 < h) : 1 ≤ power δ h :=
  Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos h₀ h₀)) q.le

theorem factor_ge (q : 0 < δ) (h₀ : 0 < h) (p : 0 < L) :
    1 ≤ factor δ h L := by
  have s : 1 ≤ (L:ℝ) := Nat.one_le_cast.mpr p
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (power_ge q h₀) s) s

theorem fee_ge (q : 0 < δ) (h₀ : 0 < h) (p : 0 < L) (k : a ≤ K) :
    (a:ℝ) ≤ fee δ h L K :=
  (Nat.cast_le.mpr (k.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64)))).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (factor_ge q h₀ p))

theorem short (h₀ : logFactor i+2 ≤ L)
    (l : (i+m+2)*(m+1) ≤ K)
    (z : (i+m+2)*j ≤ K) (w : u*v ≤ K) :
    2*(Shear.shortBill i j m h 0 0 0 + 8*u*v) ≤ L*L*(64*K) := by
  have e : 1 ≤ L := by omega
  have s : (i+m+2)*(m+logFactor i+2) ≤ L*K := by
    calc
      _ ≤ (i+m+2)*(m*L+L) := by
        have b := Nat.le_mul_of_pos_right m e
        apply Nat.mul_le_mul_left;omega
      _ = L*((i+m+2)*(m+1)) := by ring
      _ ≤ L*K := Nat.mul_le_mul_left _ l
  have y : K ≤ L*K := Nat.le_mul_of_pos_left _ e
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left L e))
  unfold Shear.shortBill
  rw [Nat.add_mul] at l
  rw [Nat.mul_add (i+m+2),← Nat.mul_assoc (i+m+2) j,Nat.mul_assoc 8,
    Nat.mul_left_comm L 64]
  omega

theorem ray (q : 0 < δ) (h₀ : logFactor i+2 ≤ L)
    (l : (i+m+2)*(m+1) ≤ K)
    (z : (i+m+2)*j ≤ K) (w : u*v ≤ K) :
    power δ h * (2*(Shear.shortBill i j m h 0 0 0 + 8*u*v):ℕ) ≤ fee δ h L K := by
  have b : 0 ≤ power δ h := by unfold power;positivity
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (short (h:=h) h₀ l z w)) b).trans ?_
  unfold fee factor
  rw [Nat.cast_mul (L*L),Nat.cast_mul L,← mul_assoc,← mul_assoc]

end NR15.Flag.Aux.Replay

