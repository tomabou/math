import NR53.Skew

/-! A directed induced cycle from a minimal nonempty set
supporting a successor at every vertex. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open Finset
variable {H : Type} {E : H → H → Prop} {X : Finset H}

def Total (E : H → H → Prop) (X : Finset H) :=
  X.Nonempty ∧ ∀ i ∈ X, ∃ j ∈ X, E i j

theorem cycle (h : Total E X) :
    ∃ Y ⊆ X, Y.Nonempty ∧ ∃ σ : Equiv.Perm ↥Y,
      ∀ i j : ↥Y, E i.val j.val ↔ σ i = j := by
  classical
  obtain ⟨Y,m,few⟩ := exists_min_image (X.powerset.filter (Total E)) Finset.card
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨l,ne,edge⟩ := mem_filter.mp m
  have sub := mem_powerset.mp l
  have : Nonempty ↥Y := ne.to_subtype
  have all (d : ↥Y → ↥Y) (hd : ∀ i, E i.val (d i).val) : Function.Bijective d := by
    let Z := univ.image (fun i => (d i).val)
    have s : Z ⊆ Y := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (d j).property
    have valid : Total E Z := by
      refine ⟨univ_nonempty.image _,?_⟩
      intro i hi
      let j : ↥Y := ⟨i,s hi⟩
      exact ⟨_,mem_image_of_mem _ (mem_univ j),hd j⟩
    have eq := eq_of_subset_of_card_le s (few _ (mem_filter.mpr
      ⟨mem_powerset.mpr (s.trans sub),valid⟩))
    suffices p : Function.Surjective d from ⟨Finite.injective_iff_surjective.mpr p,p⟩
    intro i
    obtain ⟨j,_,u⟩ := mem_image.mp (show i.val ∈ Z from eq.symm ▸ i.property)
    exact ⟨j,Subtype.ext u⟩
  have choose (i : ↥Y) : ∃ j : ↥Y, E i.val j.val := by
    obtain ⟨j,m,w⟩ := edge i i.property
    exact ⟨⟨j,m⟩,w⟩
  choose d hd using choose
  refine ⟨Y,sub,ne,Equiv.ofBijective d (all d hd),?_⟩
  intro i j
  change E i.val j.val ↔ d i = j
  refine ⟨fun e => ?_,fun e => e ▸ hd i⟩
  obtain ⟨k,u⟩ := (all d hd).2 j
  have b : Function.Injective (Function.update d i j) := (all _ (by
    intro z
    by_cases q : z = i
    · subst z; rw [Function.update_self]; exact e
    rw [Function.update_of_ne q]
    exact hd _)).1
  by_cases q : k = i
  · exact q ▸ u
  exact (q (b (by rw [Function.update_of_ne q,Function.update_self,u]))).elim

end NR15.Root.Path
