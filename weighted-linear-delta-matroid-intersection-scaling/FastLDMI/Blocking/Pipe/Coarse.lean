import FastLDMI.Blocking.Pipe.Merge

/-! Coarsening never splits earlier classes. The number of
different old roots touched by one failure is charged by one token
plus the decrease in the number of classes. -/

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


def Coarse (T : Finset I) (φ ψ : I → I) :=
  ∀ i ∈ T, ∀ j ∈ T, φ i = φ j → ψ i = ψ j

omit [Fintype I]

omit [LinearOrder I] in
theorem Coarse.refl : Coarse T φ φ := fun _ _ _ _ g => g

omit [LinearOrder I] in
theorem Coarse.trans {χ : I → I}
    (a : Coarse T φ ψ) (b : Coarse T ψ χ) : Coarse T φ χ :=
  fun i m j n e => b i m j n (a i m j n e)

theorem Coarse.apply (a : Coarse T φ ψ) (m : i ∈ T) :
    fiber T φ i ⊆ fiber T ψ i :=
  fun j n => in_fiber.mpr ⟨(in_fiber.mp n).1,a j (in_fiber.mp n).1 _ m (in_fiber.mp n).2⟩

theorem Coarse.grouped (a : Coarse T φ ψ) (k : U ⊆ T)
    (s : Grouped (fiber T φ) U) : Grouped (fiber T ψ) U := by
  intro i m j n
  have h := self_fiber (φ:=φ) (k m)
  rw [s _ m _ n] at h
  exact fiber_same (a i (k m) j (k n) (in_fiber.mp h).2)

theorem recolored (T : Finset I) (φ : I → I) (U : Finset I) :
    Coarse T φ (repaint (cluster T φ U) φ) := by
  intro i m j n e
  by_cases u : i ∈ cluster T φ U
  · exact repaint_eq u (in_cluster.mpr ⟨n,e ▸ (in_cluster.mp u).2⟩)
  have t : j ∉ cluster T φ U :=
    fun t => u (in_cluster.mpr ⟨m,e.symm ▸ (in_cluster.mp t).2⟩)
  rw [repaint,if_neg u,repaint,if_neg t,e]

theorem rejoined (a : U ⊆ T) :
    Grouped (fiber T (repaint (cluster T φ U) φ)) U :=
  fun _ k _ l => fiber_same (repaint_eq (clustered a k) (clustered a l))


theorem merge_decrease (s : U ⊆ T) (φ : I → I) :
    (T.image (repaint (cluster T φ U) φ)).card + (U.image φ).card ≤
      (T.image φ).card + 1 := by
  let M := cluster T φ U
  let f := repaint M φ
  have a : T.image f ⊆ (T.image φ \ U.image φ) ∪ M.image f := by
    intro i k
    obtain ⟨j,n,rfl⟩ := mem_image.mp k
    by_cases m : j ∈ M
    · exact mem_union_right _ (mem_image_of_mem _ m)
    have eq : f j = φ j := if_neg m
    rw [eq]
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem _ n,
      fun h => m (in_cluster.mpr ⟨n,h⟩)⟩)
  have b : (M.image f).card ≤ 1 := by
    apply card_le_one.mpr
    intro i m j n
    obtain ⟨x,u,rfl⟩ := mem_image.mp m
    obtain ⟨y,v,rfl⟩ := mem_image.mp n
    exact repaint_eq u v
  have v := (card_le_card a).trans (card_union_le _ _)
  have d := card_sdiff_add_card_eq_card (image_mono (f:=φ) s)
  change (T.image f).card + _ ≤ _
  omega

end
end FastLDMI.Blocking.Route.Pipe
