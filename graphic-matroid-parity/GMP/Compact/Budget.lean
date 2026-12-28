import GMP.Compact.Measured

/-! # Passing both asymptotic estimates through the scalar wrapper -/

namespace GMP.Compact

open Reduction.ArrayCode

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem inside_le (h : 0 < G.retained.card) :
    allowance G.active.card G.retained.card ≤ Simplified.rate G := by
  have ha := G.active_pos h
  have hn := ha.trans_le G.active_le
  rw [allowance_pos ha,Simplified.rate,allowance_pos hn]
  refine le_min ?_ (Simplified.reduced_le G)
  have av : (G.active.card : ℝ) ≤ n := Nat.cast_le.mpr G.active_le
  have ap : 1 ≤ 2 * (G.active.card : ℝ) := by
    exact_mod_cast (show 1 ≤ 2*G.active.card by omega)
  exact add_le_add av (mul_le_mul
    (mul_le_mul (Nat.cast_le.mpr G.retained_le) (Real.sqrt_le_sqrt av)
      (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    (Real.log_le_log (zero_lt_one.trans_le ap)
      (mul_le_mul_of_nonneg_left av (by norm_num)))
    (Real.log_nonneg ap) (by positivity))

theorem outside_le :
    ((131+65*n+636*m : ℕ) : ℝ) ≤ factor 0 * Simplified.rate G := by
  have base := factor_ge (C := 0) le_rfl
  have pos : 0 ≤ factor 0 := le_trans (by norm_num) base
  rw [Simplified.rate,mul_min_of_nonneg _ _ pos]
  apply le_min
  · by_cases hn : 0 < n
    · have hm : (m : ℝ) ≤ m * Time.W n :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (Time.W_one hn)
      have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [allowance_pos hn,factor]
      push_cast
      linarith only [hm,one,Time.setup_le_target hn m]
    have zero := Nat.eq_zero_of_not_pos hn
    have no : m = 0 := by
      by_contra h
      have lt := (G.edge (⟨0,Nat.pos_of_ne_zero h⟩,false)).1.isLt
      omega
    rw [no,zero,allowance]
    simpa using (show (131:ℝ) ≤ factor 0 by linarith only [base])
  have hp := Simplified.linear_le G
  refine le_trans ?_ (mul_le_mul_of_nonneg_right base
    (le_trans (by positivity) hp))
  push_cast
  linarith only [hp,Nat.cast_nonneg (α := ℝ) n]

theorem budget (f : Body) {C : ℝ} (pos : 0 ≤ C)
    (good : 0 < G.retained.card → Meets C G.pack.reduced (f (Reduction.ArrayCode.encode G.pack.reduced))) :
    Correct G (outer f (Reduction.ArrayCode.encode G)) ∧
    ((outer f (Reduction.ArrayCode.encode G)).2 : ℝ) ≤ (factor 0 + C) * Simplified.rate G := by
  obtain ⟨ok,cost⟩ := measured G f (fun h => ⟨(good h).1,(good h).2.1⟩)
  refine ⟨ok,(Nat.cast_le.mpr cost).trans ?_⟩
  rw [Nat.cast_add,add_mul]
  refine add_le_add (outside_le G) ?_
  rw [term]
  split
  · rw [Nat.cast_zero]
    exact mul_nonneg pos (zero_le_one.trans (Simplified.one_le G))
  next h =>
    have ht := Nat.pos_of_ne_zero h
    exact (good ht).2.2.trans (mul_le_mul_of_nonneg_left (inside_le G ht) pos)

end GMP.Compact
