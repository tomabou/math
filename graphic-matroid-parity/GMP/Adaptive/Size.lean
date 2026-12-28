import GMP.Adaptive.Rate

/-! # Actual index sizes in the adaptive branch -/

namespace GMP.Adaptive

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem criterion (L : ℕ) :
    allowed G L = true ↔ G.retained.card ≤ L + Nat.log 4 (n+m+1) := by
  rw [allowed,decide_eq_true_eq,← Nat.le_log_iff_pow_le (by decide) (show n + m + 1 ≠ 0 by omega)]
  omega

/-- In fact the square of every power of two used to enumerate
the masks is bounded by a fixed multiple of the input volume. -/
theorem square_le (L j : ℕ) (ok : allowed G L = true) (hj : j ≤ G.retained.card) :
    (2^j)^2 ≤ 4^L * (n+m+1) := by
  rw [← pow_mul,mul_comm j, pow_mul,show (2:ℕ)^2 = 4 by decide]
  exact (Nat.pow_le_pow_right (by decide) hj).trans (gate_bound _ _ _ (of_decide_eq_true ok))

end GMP.Adaptive
