import Rank2.Reference.Certified
import Rank2.Uniform.Prefix

/-! The explicit reference meter bounds the number of multipliers
examined. Once the meter is reached the direct solver already fits the
a priori bound for that shape. -/
set_option autoImplicit false
namespace Rank2.Synth
open Reference

def bounded (s : ℕ) : Family := fun n p m full =>
  match tryFirst (propose s n p m full) (meter n p m full) 0 with
  | none => solve n p m full
  | some t =>
    if n = 0 ∨ p = 0 then Grid.trivial n p m else deliver t

theorem bounded_rate {s : ℕ} {ε : ℝ} (hs : Covered s) (he : slack s ≤ ε) :
    Contract ε (bounded s) := by
  obtain ⟨c,_,hc⟩ := id hs
  apply substitute ((slack_pos _).trans_le he) (contract hs he) c
  intro n p m full
  rw [bounded,first_option hs]
  by_cases h : best hs n p m full < meter n p m full
  · rw [ite_eq_left h]
    exact .inr rfl
  · rw [ite_eq_right h]
    have h₁ := (le_of_not_gt h).trans (best_le hs hc n p m full)
    have h₂ : 0 < (extent n p m)^2 := pow_pos (by unfold extent;omega) 2
    exact .inl ⟨rfl,h₁.trans (Nat.le_mul_of_pos_right _ h₂)⟩

end Rank2.Synth
