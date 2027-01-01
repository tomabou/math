import FastLDMI.Blocking.Preprocess
import FastLDMI.Blocking.Issue

/-! Absorb the common logarithmic overhead. This estimate uses the
arbitrary positive exponent of the final algorithm and does not
enter the computation. -/

namespace FastLDMI.Blocking
open MM
noncomputable section

variable {ε C : ℝ} {w d k m n : ℕ}

def logFactor (ε : ℝ) := 1 / (ε/2) / Real.log 2 + 1
def sparseFactor (ε : ℝ) := 64*(logFactor ε)^2+8

theorem sparseFactor_pos : 0 < sparseFactor ε := by
  unfold sparseFactor
  positivity

theorem log_cost (e : 0 < ε) (p : 1 ≤ n) (t : m ≤ n) :
    (Sparse.levels m:ℝ) ≤ logFactor ε * (n:ℝ)^(ε/2) := by
  have b : (2:ℝ)^n.log2 ≤ n := by
    exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have h := (Real.log_le_log (by positivity) b).trans
    (Real.log_le_rpow_div (Nat.cast_nonneg n) (half_pos e))
  rw [Real.log_pow] at h
  have a : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have x : (m.log2:ℝ) ≤ (n:ℝ)^(ε/2) / (ε/2) / Real.log 2 :=
    (Nat.cast_le.mpr (Regions.log_monotone t)).trans ((le_div_iff₀ a).mpr h)
  have y := Real.one_le_rpow (show (1:ℝ) ≤ n from by exact_mod_cast p) (half_pos e).le
  unfold Sparse.levels logFactor
  push_cast
  exact (add_le_add x y).trans (le_of_eq (by ring))

theorem sparse_cost (e : 0 < ε) (p : 1 ≤ n) (t : m ≤ n) :
    (Sparse.Step.fee m:ℝ) ≤ sparseFactor ε * (n:ℝ)^ε := by
  have q := pow_le_pow_left₀ (Nat.cast_nonneg _) (log_cost e p t) 2
  have x := Real.one_le_rpow (show (1:ℝ) ≤ n from by exact_mod_cast p) e.le
  have y : ((n:ℝ)^(ε/2))^2 = (n:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [mul_pow,y] at q
  unfold Sparse.Step.fee Sparse.Core.fee Sparse.price sparseFactor
  push_cast
  linarith

theorem tariff_cost (e : 0 < ε) (t : 8*w+1 ≤ n) :
    (Regions.tariff w:ℝ) ≤ 3*sparseFactor ε*(n:ℝ)^ε := by
  have p : 1 ≤ n := by omega
  have x := sparse_cost e p (show 4*w+1 ≤ n from by omega)
  have y := sparse_cost e p (show w ≤ n from by omega)
  have z := sparse_cost e p (show 4*w+4*w+1 ≤ n from by omega)
  unfold Regions.tariff Regions.fee Emit.Dir.priceAt
  push_cast
  linarith

theorem tariff_scale (e : 0 < ε) (t : 8*w+1 ≤ n) (k : ℕ) :
    (((w+1)^2 * Regions.tariff w : ℕ):ℝ) ≤ 3*sparseFactor ε*Root.scale n k ε := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have l : ((w+1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have u : 1 ≤ Real.sqrt (1+(k:ℝ)) := Real.le_sqrt_of_sq_le (by simp)
  have a : 0 < sparseFactor ε := sparseFactor_pos
  rw [Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ (n:ℝ)^2 * (3*sparseFactor ε*(n:ℝ)^ε) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) l _) (tariff_cost e t)
        (by positivity) (by positivity)
    _ = 3*sparseFactor ε*(n:ℝ)^(2+ε) := by
      rw [Real.rpow_add p,Real.rpow_two]; ring
    _ ≤ _ := by
      unfold Root.scale
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) u

end
end FastLDMI.Blocking
