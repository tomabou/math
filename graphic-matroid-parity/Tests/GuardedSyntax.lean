import GMP
import Tests.LiteralBits
import Tests.SafeNames

namespace GMP.Execution.Ownership.SafeNames

open Constants

/-- The guarded solver satisfies both structural checks on the same program and log. -/
theorem audited :
    Bounded.Library (ZMod 2) ∧
    LiteralBits.All (Bounded.header (ZMod 2)) ∧
    LiteralBits.Expression (Bounded.load (ZMod 2)) ∧
    LiteralBits.All (Bounded.update (ZMod 2)) ∧
      ∃ p : GraphicCode, literals p = [] ∧ LiteralBits.All p ∧ p.noFill = true ∧
        (∀ x, p.Defined x ∧ ∃! z, p.Safe x z) ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
            ∃! z, Strict.Outcome p C h z ∧ Account p n m a z := by
  obtain ⟨lib,p,small,rest⟩ := joint GMP.safeguarded
  exact ⟨lib,(LiteralBits.all_iff _).mp lib.1.2,(LiteralBits.term_iff _).mp lib.2.1.2,
    (LiteralBits.all_iff _).mp lib.2.2.2,p,small,(LiteralBits.all_iff _).mp small,rest⟩

end GMP.Execution.Ownership.SafeNames
