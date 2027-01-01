import FastLDMI.Execution.Control.Caps
import FastLDMI.Numeric.Dynamic.UpperAttempt
import FastLDMI.Global.Join.Geometry

/-! The actual number of terminal pairs returned by an attempt bounds all succeeding arithmetic. The next cap satisfies the same invariant, including on a reset. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open LDMI LDMI.Check Numeric.Dynamic.Doubling

def retryChecks {I : Type} (d : Data (Fin t) I) (q : Cap) (g n : ℕ) :=
  Safe (8*n) code (d.M,d.ceiling,q.root,q.odd) ∧ Safe (8*n) guardCode g ∧
    (g ≠ 0 → Safe (8*n) changeCode (g,q.goal,q.root,q.odd))

theorem retry_safe {K : Type} [Field K] {d : Global.Label m i}
    (w : Global.Geometry m i n u d) {q : Cap} (goal : q.goal ≤ d.M^2)
    {x y : Face (Global.Term m i) (Fin i) K} {g k : ℕ}
    (r : Doubling.Result d x q y g k) :
    retryChecks d q g n ∧ (Chart.afterCap q g).goal ≤ d.M^2 := by
  have a : g ≤ q.goal ∧ 2*g ≤ d.M^2 := by
    rcases r with ⟨rfl,_⟩|⟨U,_,_,_,_,gain,_,h,_⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · have e := Finset.card_le_univ U
      rw [gain,Fintype.card_fin] at e
      exact ⟨h,e.trans (w.terms.trans w.size.cover)⟩
  have c := header_safe q w.size.height goal (w.ceiling.trans_le w.pairs)
  obtain ⟨h,t⟩ := change_safe q w.size.height goal a.1
  refine ⟨⟨c,t,fun _ => h⟩,?_⟩
  unfold Chart.afterCap
  split
  · rw [Cap.double]
    omega
  · exact q.pos_goal.trans_le goal

end FastLDMI.Steps.Arithmetic
