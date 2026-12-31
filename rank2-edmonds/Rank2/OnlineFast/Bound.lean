import Rank2.OnlineFast.Tower

/-! The cost estimate holds for the specific program executed by towerEC. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast

theorem tower_ok (k t : ℕ) (hk : 2 ≤ k) :
    Valid (tower k t) (costC k*(t+1)*(2*k)^t) (4*(stageC k^2)^t) := by
  induction t with
  | zero =>
    rw [tower]
    simp only [pow_zero,zero_add,mul_one]
    intro K _ _ g h z W a b hh hz hw he ha hb
    obtain ⟨hw',hb'⟩ := leaf_valid k K g h z W a b hh hz hw he ha hb
    exact ⟨hw'.weaken (by unfold costC; omega) le_rfl,hb'⟩
  | succ t ih =>
    rw [tower]
    have hu : 1 ≤ 4*(stageC k^2)^t := by
      have := stageC_pos k
      exact Nat.le_mul_of_pos_left _ (by decide) |>.trans' (one_le_pow₀ (one_le_pow₀ this))
    intro K _ _ g h z W a b hh hz hw he ha hb
    obtain ⟨hw',hb'⟩ := layer_valid hu ih K g h z W a b hh hz hw he ha hb
    have ht : stageC k*(4*(stageC k^2)^t*stageC k) = 4*(stageC k^2)^(t+1) := by
      rw [pow_succ]; ring
    rw [ht] at hw' hb'
    refine ⟨hw'.weaken ?_ le_rfl,hb'⟩
    have h₁ : 1 ≤ (2*k)^t := one_le_pow₀ (by omega)
    have h₂ : span k t ≤ (2*k)^t := (span_pow k t).trans_le (Nat.pow_le_pow_left (by omega) t)
    calc
      _ ≤ 2*k*(branchW k*(2*k)^t+costC k*(t+1)*(2*k)^t+2*(2*k)^t)+rebuildW k*(2*k)^t :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₂) _) (Nat.le_mul_of_pos_right _ h₁)))
          (Nat.mul_le_mul_left _ h₂)
      _ = costC k*(t+1)*(2*k)^(t+1) + (2*k*(branchW k+2)+rebuildW k)*(2*k)^t := by
        rw [pow_succ]; ring
      _ ≤ costC k*(t+1)*(2*k)^(t+1) + costC k*(2*k)^(t+1) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul (by unfold costC; omega)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))) _
      _ = _ := by ring

end Rank2.OnlineFast

