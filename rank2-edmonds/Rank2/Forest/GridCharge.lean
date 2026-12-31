import Rank2.Forest.GridKernels

/-! The global refreshes cost M^(11/4+δ). All the local trials together
cost M^(17/8+δ/2). Both fit even in the rank-only budget. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Assembly

variable {m n p w t k : ℕ} {A s δ : ℝ}

theorem side_le (m : ℕ) : (side m:ℝ) ≤ 2 * (width m:ℝ)^(1/2:ℝ) := by
  have h₁ : (1:ℝ) ≤ (width m:ℝ)^(1/2:ℝ) := Real.one_le_rpow (width_one m) (by norm_num)
  have h₂ : (Nat.sqrt (width m) : ℝ) ≤ (width m:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le (width m)
  unfold side
  push_cast
  linarith

theorem side_power (m : ℕ) (hs : 0 < s) :
    (side m:ℝ)^s ≤ (2:ℝ)^s*(width m:ℝ)^(s/2) := by
  have h := Real.rpow_le_rpow (by positivity) (side_le m) hs.le
  rwa [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul (by positivity),show (1:ℝ)/2*s = s/2 by ring] at h

def sweepC (A s : ℝ) := 14*A+4*(10*A*2^s+16)

theorem sweep_budget (full : Bool) (hδ : 0 < δ) (hA : 0 < A)
    (ht : (t:ℝ) ≤ A*(width m:ℝ)^(9/4+δ))
    (hk : (k:ℝ) ≤ A*(side m:ℝ)^(9/4+δ)) :
    (sweepW m t k:ℝ) ≤ sweepC A (9/4+δ)*(width m:ℝ)^(exponent full δ) := by
  let s := 9/4+δ
  let M : ℝ := width m
  have hs : 0 < s := by unfold s;linarith
  have hM : 1 ≤ M := width_one m
  have hm : 0 < M := by linarith
  have hp : s+1/2 ≤ exponent full δ := by cases full <;> simp [s,exponent] <;> linarith
  have hq : 1+s/2 ≤ exponent full δ := by cases full <;> simp [s,exponent] <;> linarith
  have h₁ : (side m:ℝ)* (7*t) ≤ 14*A*M^(exponent full δ) := by
    calc
      _ ≤ (2*M^(1/2:ℝ)) * (7*(A*M^s)) :=
        mul_le_mul (side_le m) (mul_le_mul_of_nonneg_left ht (by norm_num))
          (by positivity) (by positivity)
      _ = 14*A*M^(s+1/2) := by rw [Real.rpow_add hm s (1/2)];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM hp) (by positivity)
  have hv : (moveW k:ℝ) ≤ (10*A*2^s+16)*M^(s/2) := by
    have he := hk.trans (mul_le_mul_of_nonneg_left (side_power m hs) hA.le)
    have h₀ : (1:ℝ) ≤ M^(s/2) := Real.one_le_rpow hM (by positivity)
    change (moveW k:ℝ) ≤ (10*A*2^s+16)*(width m:ℝ)^(s/2)
    unfold moveW
    push_cast
    unfold M at h₀
    linarith only [he,h₀]
  have hx : (side m:ℝ)*side m ≤ 4*M := by
    have h := mul_self_le_mul_self (by positivity) (side_le m)
    calc
      _ ≤ _ := h
      _ = 4*M := by rw [← Real.sqrt_eq_rpow];unfold M;nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ width m by positivity)]
  have h₂ : (side m:ℝ)*side m*moveW k ≤ 4*(10*A*2^s+16)*M^(exponent full δ) := by
    calc
      _ ≤ (4*M)*((10*A*2^s+16)*M^(s/2)) := mul_le_mul hx hv (by positivity) (by positivity)
      _ = 4*(10*A*2^s+16)*M^(1+s/2) := by rw [Real.rpow_add hm,Real.rpow_one];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM hq) (by positivity)
  unfold sweepW sweepC
  push_cast
  rw [mul_add,← mul_assoc (side m:ℝ) (side m:ℝ),add_mul (14 * A)]
  exact add_le_add h₁ h₂

end Rank2.Triple
