import Rank2.Reference.Budget
import Rank2.Static.Reference

/-! Substitution of the metered small path preserves every clause of
the theorem, including the qualification on the very same execution. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Polynomial

theorem substitute {ε : ℝ} (hε : 0 < ε) {f g : Family} (hf : Contract ε f)
    (c : ℕ) (hg : ∀ n p m full,
      (g n p m full = solve n p m full ∧ meter n p m full ≤ limit c n p m) ∨
      g n p m full = f n p m full) : Contract ε g := by
  obtain ⟨D,P,hD,H⟩ := hf
  refine ⟨D+c,P+peakBudget c,by positivity,fun n p m full => ?_⟩
  dsimp only
  rcases hg n p m full with ⟨he,hle⟩|he
  · rw [he]
    refine ⟨simple n p m full,fun K _ _ a h => ?_,fun a => ?_⟩
    · obtain ⟨hr,_,hs⟩ := solution full a h
      refine ⟨hr,Code.work_le _ _ _,(Nat.cast_le.mpr (solve_longest n p m full)).trans ((small_work hε hle).trans ?_),hs⟩
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity)
    · rw [eval_add]
      exact (small_height hle a).trans (Nat.le_add_left ..)
  rw [he]
  obtain ⟨hs,hh,hp⟩ := H n p m full
  refine ⟨hs,fun K _ _ a h => ?_,fun a => ?_⟩
  · obtain ⟨hr,hu,hw,ho⟩ := hh K a h
    exact ⟨hr,hu,hw.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)),ho⟩
  · rw [eval_add]
    exact (hp a).trans (Nat.le_add_right ..)

theorem certified {ε : ℝ} (hε : 0 < ε) {f : Family} (hf : Contract ε f)
    (c : ℕ) : Contract ε (useSmall c f) := by
  apply substitute hε hf c
  intro n p m full
  rw [useSmall]
  split
  · exact Or.inl ⟨rfl,by assumption⟩
  · exact Or.inr rfl

end Rank2.Reference
