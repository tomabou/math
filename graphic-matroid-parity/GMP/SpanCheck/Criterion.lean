import GMP.Greedy.Components

/-!
# A certificate from the components of the selected forest

If each input edge stays within a component of the current selection,
all its columns lie in the span of the selected columns. A feasible
selection then has maximum cardinality, even in a disconnected graph.
-/

namespace GMP.SpanCheck

open Greedy Instance

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {J : Finset (Fin m)}
  {c : Color n}

def Spans (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) : Prop :=
  ∀ e, G.incidence e ∈ space G (positions J)

theorem spans_iff (h : Components G (positions J) c) :
    Spans G J ↔ ∀ e, c (G.edge e).1 = c (G.edge e).2 := by
  unfold Spans
  simp only [incidence_diff,h.span_iff]

theorem dimension (hf : G.Feasible J) :
    Module.finrank (ZMod 2) (space G (positions J)) = 2 * J.card := by
  unfold space
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card (G.independent_of_forest hf).linearIndependent_restrict).trans
    ((Fintype.card_coe (positions J)).trans (card_positions J))

theorem optimum (hf : G.Feasible J) (h : Spans G J) : G.Maximum J := by
  refine ⟨hf,?_⟩
  intro T ht
  have sub : space G (positions T) ≤ space G (positions J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,_,rfl⟩
    exact h e
  have bound := Submodule.finrank_mono sub
  rw [dimension ht,dimension hf] at bound
  omega

end GMP.SpanCheck
