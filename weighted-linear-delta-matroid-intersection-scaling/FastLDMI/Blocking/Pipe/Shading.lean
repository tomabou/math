import FastLDMI.Blocking.Pipe.Shadow

/-! Refining a current root assignment never decreases the number of suffix representatives. -/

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

omit [Fintype I]

theorem Full.merges (v : Full T φ U) : Shadows T φ (repaint U φ) := by
  intro i j l r e
  by_cases m : i ∈ U
  · exact repaint_eq m (v.2 _ m (in_fiber.mpr ⟨r,e.symm⟩))
  have n : j ∉ U := fun q => m (v.2 _ q (in_fiber.mpr ⟨l,e⟩))
  simp [repaint,m,n,e]

namespace Shadows

theorem roots (h : Shadows T φ ψ) (g : Scheme T H φ B)
    (f : Scheme T H ψ B) (m : i ∈ T) : ψ i ≤ φ i := by
  have q := g.roots _ m
  exact (h q.1 m q.2.1) ▸ (f.roots _ q.1).2.2

theorem fixed (h : Shadows T φ ψ) (g : Scheme T H φ B)
    (f : Scheme T H ψ B) (m : i ∈ T) : φ (ψ i) = ψ i := by
  have n := f.roots _ m
  exact le_antisymm ((g.roots _ n.1).2.2) (by simpa only [n.2.1] using h.roots g f n.1)

theorem occupied (h : Shadows T φ ψ) (g : Scheme T H φ B)
    (f : Scheme T H ψ B) : anchors H ψ T ⊆ anchors H φ T := by
  intro j m
  obtain ⟨⟨i,n,rfl⟩,q⟩ := anchors_mem.mp m
  exact anchors_mem.mpr ⟨⟨_,(f.roots _ n).1,h.fixed g f n⟩,q⟩

end Shadows

namespace Lane

variable [DecidableEq K] {qs : List (Query I K)} {ts : List (Tree I)}

theorem Panel.shadows (g : Scheme T H φ B) (p : Panel o T H B φ qs ts ψ) :
    Shadows T φ ψ := by
  induction p with
  | nil => exact Shadows.refl _ _
  | cons a b ih =>
    have v := a.full g
    exact Shadows.chain v.merges (ih (g.merge v))

end Lane

end
end FastLDMI.Blocking.Route.Pipe
