import NR15.Root.Observation

/-! A block restoring a singleton at an isolated position must restore
two, never exchange one for another. This uses the original paired
linear exchange theorem, even when the two endpoints are incomparable. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset
open scoped symmDiff
variable {F L : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {D : Prices r e} {w : Fin p → ℤ} {B J K : Selection p} {I T U : Selection r}
  [Fintype L] [DecidableEq L] {i : Fin r}

theorem same_refl (D : Prices r e) (i : Fin r) : D.same i i := fun _ _ => Iff.rfl

theorem same_rev {j : Fin r} (a : D.same i j) : D.same j i :=
  fun _ h => (a _ h).symm

theorem block_same (h : Feasible A w D B I) (x : Tight A w D B I J T)
    (y : Tight A w D B I K U) (P : Partition A J K T U L)
    {j : Fin r} (hi : i ∈ T) (hj : j ∈ U) (c : P.unit i = P.unit j) :
    D.same i j := by
  let k := P.unit i
  have wi : i ∈ piece P.unit k T := mem_piece.mpr ⟨hi,rfl⟩
  have wj : j ∈ piece P.unit k U := mem_piece.mpr ⟨hj,c.symm⟩
  have := card_pos.mpr (show (piece P.unit k T).Nonempty from ⟨i,wi⟩)
  have := card_pos.mpr (show (piece P.unit k U).Nonempty from ⟨j,wj⟩)
  have := P.width k
  have m : piece P.unit k T = {i} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr wi) (by rw [card_singleton]; omega)).symm
  have n : piece P.unit k U = {j} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr wj) (by rw [card_singleton]; omega)).symm
  exact Prices.same_of_swap m n
    ((Prices.replace_start (h.tight_zero x) _).symm.trans
      (h.tight_zero (tie_blocks h x y P k)))

theorem gain_block (h : Feasible A w D B I) (x : Tight A w D B I J T)
    (y : Tight A w D B I K U) (P : Partition A J K T U L)
    (hi : i ∈ U \ T) (iso : ∀ j ∈ T \ U, ¬D.same j i) :
    T ⊆ P.rest (P.unit i) ∧ (P.rest (P.unit i) \ T).card = 2 := by
  let k := P.unit i
  obtain ⟨iu,it⟩ := mem_sdiff.mp hi
  have sub : T ⊆ P.rest k := by
    intro j jt
    by_cases c : P.unit j = k
    · by_cases ju : j ∈ U
      · exact mem_swapPart.mpr (.inr ⟨ju,c⟩)
      · exact (iso j (mem_sdiff.mpr ⟨jt,ju⟩) (block_same h x y P jt iu c)).elim
    · exact mem_swapPart.mpr (.inl ⟨jt,c⟩)
  have pos : 0 < (P.rest k \ T).card := card_pos.mpr
    ⟨i,mem_sdiff.mpr ⟨mem_swapPart.mpr (.inr ⟨iu,rfl⟩),it⟩⟩
  have bound : (P.rest k \ T).card ≤ 2 := by
    rw [Partition.rest,swap_sdiff]
    refine (card_le_card (filter_subset_filter _ sdiff_subset)).trans ?_
    exact (Nat.le_add_left _ _).trans (P.width k)
  have := card_sdiff_add_card_eq_card sub
  have := x.basis.2
  have : 2*(P.next k).card + (P.rest k).card = r := (P.step k).2
  change T ⊆ P.rest k ∧ (P.rest k \ T).card = 2
  exact ⟨sub,by omega⟩

theorem drop_block (h : Feasible A w D B I) (x : Tight A w D B I J T)
    (y : Tight A w D B I K U) (P : Partition A J K T U L)
    (hi : i ∈ T \ U) (iso : ∀ j ∈ U \ T, ¬D.same i j) :
    P.rest (P.unit i) ⊆ T ∧ (T \ P.rest (P.unit i)).card = 2 := by
  let k := P.unit i
  obtain ⟨it,iu⟩ := mem_sdiff.mp hi
  have sub : P.rest k ⊆ T := by
    intro j q
    rcases mem_swapPart.mp q with ⟨jt,_⟩|⟨ju,c⟩
    · exact jt
    by_contra jt
    exact iso j (mem_sdiff.mpr ⟨ju,jt⟩) (block_same h x y P it ju c.symm)
  have pos : 0 < (T \ P.rest k).card := card_pos.mpr
    ⟨i,by rw [Partition.rest,sdiff_swap]; exact mem_piece.mpr ⟨hi,rfl⟩⟩
  have bound : (T \ P.rest k).card ≤ 2 := by
    rw [Partition.rest,sdiff_swap]
    refine (card_le_card (filter_subset_filter _ sdiff_subset)).trans ?_
    exact (Nat.le_add_right _ _).trans (P.width k)
  have := card_sdiff_add_card_eq_card sub
  have := x.basis.2
  have : 2*(P.next k).card + (P.rest k).card = r := (P.step k).2
  change P.rest k ⊆ T ∧ (T \ P.rest k).card = 2
  exact ⟨sub,by omega⟩

theorem gain_whole (h : Feasible A w D B I) (x : Tight A w D B I J T)
    (y : Tight A w D B I K U) (P : Partition A J K T U L)
    (hi : i ∈ U \ T) (iso : ∀ j ∈ T \ U, ¬D.same j i) (two : (U \ T).card = 2) :
    P.rest (P.unit i) = T ∪ U := by
  obtain ⟨sub,len⟩ := gain_block h x y P hi iso
  have sub' : P.rest (P.unit i) \ T ⊆ U \ T := by
    rw [Partition.rest,swap_sdiff]
    exact piece_sub
  have eq := eq_of_subset_of_card_le sub' (two.trans len.symm).le
  ext j
  have a := Finset.ext_iff.mp eq j
  have b : j ∈ T → j ∈ P.rest (P.unit i) := fun v => sub v
  simp only [mem_union,mem_sdiff] at a ⊢
  tauto

theorem drop_whole (h : Feasible A w D B I) (x : Tight A w D B I J T)
    (y : Tight A w D B I K U) (P : Partition A J K T U L)
    (hi : i ∈ T \ U) (iso : ∀ j ∈ U \ T, ¬D.same i j) (two : (T \ U).card = 2) :
    P.rest (P.unit i) = T ∩ U := by
  obtain ⟨sub,len⟩ := drop_block h x y P hi iso
  have sub' : T \ P.rest (P.unit i) ⊆ T \ U := by
    rw [Partition.rest,sdiff_swap]
    exact piece_sub
  have eq := eq_of_subset_of_card_le sub' (two.trans len.symm).le
  ext j
  have a := Finset.ext_iff.mp eq j
  have b : j ∈ P.rest (P.unit i) → j ∈ T := fun v => sub v
  simp only [mem_inter,mem_sdiff] at a ⊢
  tauto

/-- The units consumed by the second tie lie in price classes disjoint
from every class used by the first tie. -/
def Apart (D : Prices r e) (I T U : Selection r) : Prop :=
  ∀ i ∈ I \ T, ∀ j ∈ I \ U, ¬D.same i j

theorem Apart.cover (sep : Apart D I T U) : I \ U ⊆ T := by
  intro i hi
  by_contra it
  exact sep i (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,it⟩) i hi (same_refl _ _)

theorem Apart.symm (sep : Apart D I T U) : Apart D I U T :=
  fun _ h _ g a => sep _ g _ h (same_rev a)

theorem Apart.mono {V : Selection r} (sep : Apart D I T U) (s : T ⊆ V) :
    Apart D I V U :=
  fun _ h => sep _ (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun v => (mem_sdiff.mp h).2 (s v)⟩)

theorem Apart.full (sep : Apart D I T U) (t : T ⊆ I) (u : U ⊆ I) : U ∪ T = I := by
  refine Subset.antisymm (union_subset u t) ?_
  intro i hi
  by_cases iu : i ∈ U
  · exact mem_union_left _ iu
  exact mem_union_right _ (sep.cover (mem_sdiff.mpr ⟨hi,iu⟩))

theorem Apart.diff (sep : Apart D I T U) (t : T ⊆ I) : T \ U = I \ U := by
  refine Subset.antisymm (sdiff_subset_sdiff t (Subset.refl _)) ?_
  intro i hi
  exact mem_sdiff.mpr ⟨sep.cover hi,(mem_sdiff.mp hi).2⟩

theorem disjoint_one (h : Feasible A w D B I) (no : NoNeutral A w D B I)
    (x : Tight A w D B I J T) (y : Tight A w D B I K U)
    (sep : Apart D I T U) (two : (I \ U).card = 2) : Disjoint (B ∆ J) (B ∆ K) := by
  obtain ⟨P⟩ := partition_exists y.basis x.basis
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T \ U).card by rw [sep.diff x.sub,two]; omega)
  have iso (j) (hj : j ∈ U \ T) : ¬D.same j i := by
    rw [sep.symm.diff y.sub] at hj
    exact sep j hj i (by rw [← sep.diff x.sub]; exact hi)
  have e := gain_whole h y x P hi iso (by rw [sep.diff x.sub,two])
  rw [sep.full x.sub y.sub] at e
  have z := tie_blocks h y x P (P.unit i)
  rw [e] at z
  have clear := no _ z
  refine disjoint_left.mpr ?_
  intro j l r
  have a := Finset.ext_iff.mp clear j
  simp only [Partition.next,mem_swapPart] at a
  simp only [Finset.mem_symmDiff] at l r
  by_cases q : P.pair j = P.unit i <;> tauto

end NR15.Root
