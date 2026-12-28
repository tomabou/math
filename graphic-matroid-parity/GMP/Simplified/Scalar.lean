import GMP.Simplified.Linear

/-!
# Keeping both estimates through scalar expansion

Each returned mask comes from one scalar event list. The same
program-dependent factor applies at every input size and on every
branch, including immediate return after an empty reduction.
-/

namespace GMP.Simplified

open Execution Reduction.ArrayCode

def Priced (p : GraphicCode) (C : ℝ) : Prop :=
  ∀ {n m : ℕ} (G : Instance (Fin n) (Fin m)),
    let z := p.eval (encode G)
    z.1.size = m ∧ G.Maximum (decode m z.1) ∧ (z.2.length : ℝ) ≤ C*rate G

theorem scalar {p : GMP.Solver} {C : ℝ} (nn : 0 ≤ C) (valid : Reduced p C) :
    ∃ q D, 0 ≤ D ∧ Priced q D := by
  obtain ⟨B,positive,bound⟩ := wrapped nn valid
  obtain ⟨r,same⟩ := Execution.traces (publicSolver p)
  obtain ⟨q,rfl⟩ := Execution.Code.realize r
  obtain ⟨K,_,check⟩ := q.scalar_spec
  have pos : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  refine ⟨q,K*B,mul_nonneg pos positive,?_⟩
  intro n m G
  have law := bound n m G
  rw [← same] at law
  obtain ⟨out,_,upper⟩ := check (encode G)
  refine ⟨?_,?_,?_⟩
  · rw [out]
    exact law.1
  · rw [out]
    exact law.2.1
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left law.2.2 pos)
  change ((q.eval (encode G)).2.length : ℝ) ≤ K * ((q.base.eval (encode G)).2.length : ℝ)
  exact_mod_cast upper

end GMP.Simplified
