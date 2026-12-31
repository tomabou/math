import NR53.PoolMask

/-! Scalar sums over physical rows and columns may be transferred to the set of owners. All unowned positions have the empty mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Substitute.Pool
open Matrix Finset Skew Wedge Wedge.Recover
variable {F : Type} [Field F] [DecidableEq F]
  {x r : Pool F} {E : Grid F} {g f : Child F IDs} {o : Results F IDs} {p N : ℕ}
  {V K Z : Type} [Fintype V]
  {M : Meaning F IDs V K Z} {e : Fin x.n ⊕ Fin x.n ≃ K}

def charges (p n m : ℕ) (o : Results F IDs) (h : ℕ → ℝ) :=
  (∑ i : Fin n, h (chosen p (o.1 i.val).2.2.2).card) +
  ∑ i : Fin m, h (chosen p (o.2 i.val).2.2.2).card

theorem Meaning.charge_eq (d : r.n = x.n) (a : M.Placed x r e)
    (s : Solved x r E noneChosen noneChosen g f o) (p : ℕ) (h : ℕ → ℝ)
    (n : h 0 = 0) :
    charges p x.n r.n o h = ∑ i, h (M.ids e o p i).card := by
  classical
  let pos := fun i => e.symm (M.site i)
  have inj : Function.Injective pos := e.symm.injective.comp M.site.injective
  let bill : Fin x.n ⊕ Fin x.n → ℝ :=
    Sum.elim (fun i => h (chosen p (o.1 i.val).2.2.2).card)
      (fun i => h (chosen p (o.2 i.val).2.2.2).card)
  have eq (i : V) : h (M.ids e o p i).card = bill (pos i) := by
    unfold Meaning.ids Meaning.returned Meaning.get bill pos
    cases e.symm (M.site i) <;> rfl
  simp only [eq]
  rw [← sum_image inj.injOn]
  have q : (∑ j ∈ univ.image pos, bill j) = ∑ j, bill j := by
    refine sum_subset (subset_univ _) ?_
    rintro (j|j) _ v
    · have t : chosen p (o.1 j.val).2.2.2 = ∅ := by
        by_contra t
        obtain ⟨i,l⟩ := nonempty_iff_ne_empty.mpr t
        obtain ⟨i,b⟩ := a.1 j (active_of_id (s.left _ j.isLt) (chosen_iff.mp l))
        exact v (mem_image.mpr ⟨i,mem_univ _,by simp [pos,b]⟩)
      change h (chosen p (o.1 j.val).2.2.2).card = 0
      rw [t,card_empty,n]
    · have t : chosen p (o.2 j.val).2.2.2 = ∅ := by
        by_contra t
        obtain ⟨i,l⟩ := nonempty_iff_ne_empty.mpr t
        obtain ⟨i,b⟩ := a.2 j (active_of_id (s.right _ (j.isLt.trans_eq d.symm)) (chosen_iff.mp l))
        exact v (mem_image.mpr ⟨i,mem_univ _,by simp [pos,b]⟩)
      change h (chosen p (o.2 j.val).2.2.2).card = 0
      rw [t,card_empty,n]
  rw [q,Fintype.sum_sum_type,charges,d]
  rfl

end NR53.Substitute.Pool
