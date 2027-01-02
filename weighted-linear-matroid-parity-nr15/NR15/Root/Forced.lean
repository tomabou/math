import NR15.Root.DirectSum

/-! A closed support necessarily clears a two-unit isolated site
whenever a local tight augmentation exists there. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset
open scoped symmDiff
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {D : Prices r e} {w : Fin p → ℤ} {B J K : Selection p} {I T U : Selection r}

theorem two_same (h : Feasible A w D B I) (x : Tight A w D B I K U)
    (two : (I \ U).card = 2) {i j : Fin r} (hi : i ∈ I \ U) (hj : j ∈ I \ U) :
    D.same i j := by
  by_cases n : i = j
  · exact n ▸ same_refl D i
  have eq : I \ U = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hi (singleton_subset_iff.mpr hj)
    rw [two]
    simp [n]
  intro a ha
  have z := (Prices.parity_sub x.sub _).mp (Prices.zero_iff.mp (h.tight_zero x) a ha)
  rw [eq,Prices.parity] at z
  by_cases m : i ∈ D.side a <;> by_cases q : j ∈ D.side a <;>
    simp [m,q] at z ⊢

theorem contains_two (h : Feasible A w D B I) (x : Tight A w D B I J T)
    {i : Fin r} (hi : i ∈ I \ T) :
    ∃ J' V, Tight A w D B I J' V ∧ (I \ V).card = 2 ∧
      i ∈ I \ V ∧ I \ V ⊆ I \ T ∧ B ∆ J' ⊆ B ∆ J := by
  have base : Tight A w D B I B I := Tight.refl h.basis
  obtain ⟨P⟩ := partition_exists h.basis x.basis
  have iso (j) (hj : j ∈ T \ I) : ¬D.same i j :=
    ((mem_sdiff.mp hj).2 (x.sub (mem_sdiff.mp hj).1)).elim
  have two := (drop_block h base x P hi iso).2
  refine ⟨_,_,tie_blocks h base x P (P.unit i),two,?_,?_,?_⟩
  · rw [Partition.rest,sdiff_swap]
    exact mem_piece.mpr ⟨hi,rfl⟩
  · rw [Partition.rest,sdiff_swap]
    exact piece_sub
  intro a ha
  rcases (hit_next P _ a).mp ha with z|z
  · simp at z
  exact z.1

theorem forced (h : Feasible A w D B I) (no : NoNeutral A w D B I)
    (x : Tight A w D B I J T) (done : Closed A w D B I J T)
    (y : Tight A w D B I K U) (two : (I \ U).card = 2)
    (iso : ∀ i ∈ I \ U, ∀ j ∈ I, D.same i j → j ∈ I \ U) : T ⊆ U := by
  intro i it
  by_contra iu
  have hi : i ∈ I \ U := mem_sdiff.mpr ⟨x.sub it,iu⟩
  have sep : Apart D I T U := by
    intro j hj k hk q
    have ju := iso k hk j (mem_sdiff.mp hj).1 (same_rev q)
    obtain ⟨J',V,t,l,u,s,_⟩ := contains_two h x hj
    have sv : I \ V ⊆ I \ U :=
      fun a ha => iso j ju a (mem_sdiff.mp ha).1 (two_same h t l u ha)
    have e := eq_of_subset_of_card_le sv (two.trans l.symm).le
    exact (mem_sdiff.mp (s (show i ∈ I \ V by rw [e]; exact hi))).2 it
  obtain ⟨X,u,g,_⟩ := attach_one h no x y sep two
  have z := done X _ u inter_subset_left g
  exact iu (mem_inter.mp (show i ∈ T ∩ U by rw [z]; exact it)).2

end NR15.Root
