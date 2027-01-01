import FastLDMI.Blocking.Pipe.Names

/-! A provisional palette refines the actual one. Provisional merges of a single actual color preserve this relation. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

def Shadows (T : Finset I) (φ ψ : I → I) : Prop :=
  ∀ ⦃i j⦄, i ∈ T → j ∈ T → φ i = φ j → ψ i = ψ j

variable {χ : I → I}
omit [Fintype I]

namespace Shadows

omit [LinearOrder I] in
theorem refl (T : Finset I) (φ : I → I) : Shadows T φ φ :=
  fun _ _ _ _ e => e

omit [LinearOrder I] in
theorem chain (h : Shadows T φ ψ) (k : Shadows T ψ χ) : Shadows T φ χ :=
  fun _ _ i j e => k i j (h i j e)

theorem sub (h : Shadows T φ ψ) (v : i ∈ T) : fiber T φ i ⊆ fiber T ψ i := by
  intro j m
  obtain ⟨t,e⟩ := in_fiber.mp m
  exact in_fiber.mpr ⟨t,h t v e⟩

theorem many (h : Shadows T φ ψ) (v : U ⊆ T) :
    cluster T φ U ⊆ cluster T ψ U := by
  intro j m
  rw [cluster_eq] at m
  obtain ⟨i,k,e⟩ := mem_biUnion.mp m
  rw [cluster_eq];exact mem_biUnion.mpr ⟨i,k,h.sub (v k) e⟩

theorem full (h : Shadows T φ ψ) (v : Full T ψ U) : Full T φ U :=
  ⟨v.1,fun i m => (h.sub (v.1 m)).trans (v.2 i m)⟩

theorem same (g : Scheme T H φ B) (h : Shadows T φ ψ) (v : Full T φ U)
    (s : ∀ i ∈ U, ∀ j ∈ U, ψ i = ψ j) : Shadows T (repaint U φ) ψ := by
  intro i j l r e
  by_cases m : i ∈ U
  · by_cases n : j ∈ U
    · exact s i m j n
    rw [repaint,if_pos m,repaint,if_neg n] at e
    exact (n (v.2 _ (pin_minimal m).1 (in_fiber.mpr ⟨r,
      by rw [e];exact (g.roots _ r).2.1.symm⟩))).elim
  by_cases n : j ∈ U
  · rw [repaint,if_neg m,repaint,if_pos n] at e
    exact (m (v.2 _ (pin_minimal n).1 (in_fiber.mpr ⟨l,
      by rw [←e];exact (g.roots _ l).2.1.symm⟩))).elim
  rw [repaint,if_neg m,repaint,if_neg n] at e
  exact h l r e

end Shadows

end
end FastLDMI.Blocking.Route.Pipe
