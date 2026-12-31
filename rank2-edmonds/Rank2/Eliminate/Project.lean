import Rank2.Eliminate.Systems

/-! Existential projection of a system in one distinguished variable. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate
variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
  {x : ℕ → K} {p g : U} {next : List U → Fml} {r : ℕ}

theorem single_ok (h : Suitable x g r next) (hs : mass [p] ≤ r+1) :
    (single next p g).holds x ↔ Point x [p] g := by
  rw [single]
  simp only [mass] at hs
  split
  · next he => rw [skip_point he,h _ (Nat.zero_le _)]
  · by_cases hz : p.top.eval x = 0
    · rw [branch_yes hz,h _ (by simp only [mass,U.trim];omega),trim_point hz]
    · rw [branch_no hz,U.avoids_iff hz]
      simp only [Point,common_cons,common_nil,and_true]

theorem empty_ok :
    (Fml.not g.identicallyZero).holds x ↔ Point x [] g := by
  simp only [Point,common_nil,true_and,free_iff,Fml.holds_not,U.zero_iff]

theorem eliminate_ok (x : ℕ → K) (g : U) (r : ℕ) :
    Suitable x g r (eliminate g r) := by
  induction r with
  | zero =>
    intro l hl
    cases l with
    | nil => exact empty_ok
    | cons p l => simp [mass] at hl
  | succ r ih =>
    intro l hl
    rcases l with _|⟨p,_|⟨q,l⟩⟩
    · exact empty_ok
    · exact single_ok ih hl
    · rw [eliminate]
      split
      · exact combine_ok ih (by assumption) hl
      · exact (combine_ok ih (le_of_not_ge (by assumption))
          (by simp only [mass] at *;omega)).trans swap

end Rank2.Synth.Eliminate
