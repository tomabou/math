import NR53.PulseMask
import NR53.ScanIds

/-! Enumerate just the marked rows and columns. Intersections may be visited twice, with the same value written each time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse
open Finset EchoCheck Wires
variable {F : Type} [Field F] [DecidableEq F] {m n : ℕ} {q : Mem ℕ}

abbrev Sites := (ℕ × ℕ) × Ids × Ids

theorem split_forall {a b : ℕ} {f : ℕ → Prop} :
    (∀ k < a+b, f k) ↔ (∀ k < a, f k) ∧ (∀ k < b, f (a+k)) := by
  constructor
  · exact fun h => ⟨fun k l => h k (by omega),fun k l => h _ (by omega)⟩
  · intro h k l
    by_cases t : k < a
    · exact h.1 k t
    simpa only [Nat.add_sub_of_le (le_of_not_gt t)] using h.2 (k-a) (by omega)

end NR53.Front.Pulse
