import NR15.Tier.RiCash
set_option autoImplicit false
noncomputable section
namespace NR15.Spur
open NR53 Finset
variable {a b n u k c N H Q r p w : ℕ} {δ : ℝ}


def base (N : ℕ) : ℝ := (N:ℝ)+1

theorem one_base (N : ℕ) : 1 ≤ base N := by unfold base; simp

theorem base_nat (r : n ≤ N) : (n:ℝ) ≤ base N :=
  (Nat.cast_le.mpr r).trans (le_add_of_nonneg_right zero_le_one)

theorem base_log (r : n ≤ N) : (logFactor n:ℝ) ≤ base N := by
  have s := (logFactor_mono r).trans (logarithm N)
  simpa only [base,Nat.cast_add_one] using (Nat.cast_le (α:=ℝ)).mpr s

theorem sheet_lower (p : 0 < N) (h : 0 < H) (Q : ℕ) :
    H*H*(N+1) ≤ sheet N H Q := by
  have u₀ : N+1 ≤ 10000*N := by omega
  rw [sheet,mul_comm (H*H)]
  exact (Nat.mul_le_mul u₀ (Nat.le_add_right _ _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem sheet_count (p : 0 < N) (h : 0 < H) (δ₀ : 0 ≤ δ) (Q : ℕ) :
    1 ≤ adjust δ H (sheet N H Q) := by
  apply le_trans _ (grow δ₀ h _)
  exact Nat.one_le_cast.mpr ((Nat.mul_pos (Nat.mul_pos h h) (Nat.succ_pos _)).trans_le
    (sheet_lower p h Q))

theorem base_total (δ₀ : 0 ≤ δ) (p : 0 < N) (h : 0 < H) (Q : ℕ) :
    (H*H:ℝ) * base N ≤ price δ N H Q := by
  have v₀ : sheet N H Q ≤ amount N H Q := by
    have x : 10000*N ≤ 100000*N := by omega
    unfold sheet amount
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ x)
      (by rw [pow_two];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  apply le_trans _ (grow δ₀ h (amount N H Q))
  simpa only [base,Nat.cast_mul,Nat.cast_add_one] using (Nat.cast_le (α:=ℝ)).mpr
    ((sheet_lower p h Q).trans v₀)

theorem base_total_le (δ₀ : 0 ≤ δ) (p : 0 < N) (h : 0 < H) (Q : ℕ) :
    base N ≤ price δ N H Q :=
  (le_mul_of_one_le_left (by unfold base;positivity)
    (show 1 ≤ (H:ℝ)*H by exact_mod_cast (show 1 ≤ H*H from Nat.mul_pos h h))).trans
      (base_total δ₀ p h Q)

theorem outer_budget (u₀ : n ≤ N) (δ : ℝ) (H Q : ℕ) :
    ((logFactor n+1:ℕ):ℝ)*adjust δ H (sheet N H Q) ≤ price δ N H Q := by
  have f : (logFactor n+1)*sheet N H Q ≤ amount N H Q := by
    unfold sheet amount
    rw [pow_two,← Nat.mul_assoc _ (logFactor N + 1),Nat.mul_comm (logFactor n + 1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
      (Nat.add_le_add_right (logFactor_mono u₀) _)
  rw [adjust,mul_left_comm,← Nat.cast_mul]
  exact adjust_mono f δ H

end NR15.Spur

