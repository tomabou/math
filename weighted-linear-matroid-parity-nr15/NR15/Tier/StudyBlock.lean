import NR15.Tier.Study

/-! Restrict an entire port relation to a separated piece. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset
variable {F I E V J H : Type} [Field F] [Fintype V] [Fintype E] [Fintype H] [Fintype J]
  [Fintype I] [DecidableEq V] [DecidableEq I]
  {Z : FieldBook F I E V} {f : J ↪ I} {d : H ↪ E}
  {A : Matrix I I F}

theorem Isolated.action (r : Isolated Z f d) (z : V → F) :
    (book Z f d).mat *ᵥ (z ∘ send Z f d) = (Z.mat *ᵥ z) ∘ send Z f d := by
  funext i
  exact Fintype.sum_of_injective _ (send Z f d).injective _ _
    (fun j h => by simp [r i j h]) (fun _ => rfl)

theorem Isolated.graph (r : Isolated Z f d) (q : NR15.Trace.PortGraph Z.names Z.mat A) :
    NR15.Trace.PortGraph (book Z f d).names (book Z f d).mat (A.submatrix f f) := by
  intro x
  obtain ⟨z,a,b,c⟩ := q (embed f x)
  refine ⟨z ∘ send Z f d,?_,?_⟩
  · intro i
    rw [Function.comp_apply,first,a,embed_at f.injective]
  rw [r.action]
  refine ⟨?_,?_⟩
  · intro i
    rw [Function.comp_apply,first,b]
    exact congrFun (NR15.Trace.action_sub A f x) _
  intro i k
  rw [Function.comp_apply,extra,c]

end NR15.Tier.Sector
