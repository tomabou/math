import Rank2.Prime.ExponentCall

/-! Only a constant factor separates the dimensions of the two calls. The second
instance retains the same number of variables as the first one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Polynomial

variable {n p m w : ℕ} {A ε : ℝ}

theorem overhead (n p m w : ℕ) : againW n p m w ≤ w + 105*(extent n p m)^2 := by
  let N := extent n p m
  have h₁ : side n m ≤ 2*N := by unfold side N extent; omega
  have h₂ : side p m ≤ 2*N := by unfold side N extent; omega
  have hm : m ≤ N := by unfold N extent; omega
  have hn : 1 ≤ N := by unfold N extent; omega
  calc
    _ ≤ 2*N * (2*N * (12+2) + 2) +
        (N * (2*N * (2 * (1+2) + 2) + 2) + N * (2 * (2*N * (1+2) + 2) + 2)) +
      w + N*9 := by
        unfold againW buildW
        gcongr
    _ = w + 84*N^2 + 21*N := by ring
    _ ≤ w + 105*N^2 := by nlinarith

def price (n p m : ℕ) (ε : ℝ) :=
  (extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(7/2+ε)

def scale (ε : ℝ) := (5:ℝ)^(9/4+ε)

theorem transformed (n p m : ℕ) (he : 0 < ε) :
    price (side n m) (side p m) m ε ≤ scale ε * price n p m ε := by
  have h : (extent (side n m) (side p m) m:ℝ) ≤ 5*(extent n p m:ℝ) :=
    by exact_mod_cast (show extent (side n m) (side p m) m ≤ 5*extent n p m by
      unfold extent side; omega)
  have h₁ := Real.rpow_le_rpow (by positivity) h
    (show (0:ℝ) ≤ 9/4+ε by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h₁
  have h₂ : 1 ≤ scale ε :=
    Real.one_le_rpow (by norm_num) (by linarith)
  rw [price,price,mul_add]
  exact add_le_add h₁ (le_mul_of_one_le_left (by positivity) h₂)

theorem covered (n p m : ℕ) (he : 0 < ε) :
    (extent n p m:ℝ)^2 ≤ price n p m ε := by
  have h : (1:ℝ) ≤ extent n p m :=
    by exact_mod_cast (show 1 ≤ extent n p m by unfold extent; omega)
  have h₁ := Real.rpow_le_rpow_of_exponent_le h
    (show (2:ℝ) ≤ 9/4+ε by linarith)
  rw [Real.rpow_two] at h₁
  exact h₁.trans (le_add_of_nonneg_right (by positivity))

theorem budget (he : 0 < ε) (ha : 0 < A)
    (hw : (w:ℝ) ≤ A * price (side n m) (side p m) m ε) :
    (againW n p m w:ℝ) ≤ (A*scale ε+105) * price n p m ε := by
  have hc : (againW n p m w:ℝ) ≤ w + 105*(extent n p m:ℝ)^2 :=
    by exact_mod_cast overhead n p m w
  rw [add_mul,mul_assoc]
  exact hc.trans (add_le_add (hw.trans (mul_le_mul_of_nonneg_left
    (transformed n p m he) ha.le)) (mul_le_mul_of_nonneg_left
      (covered n p m he) (by norm_num)))

end Rank2.Exponent

