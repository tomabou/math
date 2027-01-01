import FastLDMI.Blocking.Pipe.Confirm

/-! Cropping a palette to an initial interval preserves earliest representatives. -/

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

def Initial (L J : Finset I) := ∀ ⦃i⦄, i ∈ J → ∀ ⦃j⦄, j ∈ L → j ≤ i → j ∈ J

namespace Initial

theorem transit (g : Initial L J) : Initial (L \ S) (J \ S) :=
  fun _ m _ n w => mem_sdiff.mpr
    ⟨g (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 w,(mem_sdiff.mp n).2⟩

theorem diff (g : Initial L J) (m : i ∈ J) (n : j ∈ L \ J) : i < j :=
  lt_of_not_ge fun w => (mem_sdiff.mp n).2 (g m (mem_sdiff.mp n).1 w)

end Initial

namespace Palette

theorem inset (g : Initial L J) (m : Prefix A S L J)
    (a : Palette A S L φ) (u : i ∈ J \ S) : φ i ∈ J \ S := by
  have n := sdiff_subset_sdiff m.sub (Subset.rfl (s:=S)) u
  exact g.transit u (a.root n) (a.low _ n)

theorem crop (h : Guide A S L) (g : Initial L J) (m : Prefix A S L J)
    (a : Palette A S L φ) : Palette A S J φ := by
  have e := sdiff_subset_sdiff m.sub (Subset.rfl (s:=S))
  refine ⟨fun i u => in_fiber.mpr ⟨a.inset g m u,a.fixed (e u)⟩,
    fun i u => a.low _ (e u),?_⟩
  intro i u
  have z : fiber (J \ S) φ i = fiber (L \ S) φ i ∩ J := by
    ext j
    simp only [in_fiber,mem_sdiff,mem_inter]
    have w : j ∈ J → j ∈ L := fun v => m.sub v
    tauto
  obtain ⟨p,d⟩ := a.valid _ (e u)
  rw [z]
  exact ⟨_,d.crop h m ⟨i,mem_inter.mpr ⟨self_fiber (e u),(mem_sdiff.mp u).1⟩⟩⟩

end Palette

end
end FastLDMI.Blocking.Route.Pipe
