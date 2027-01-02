import NR53.Prices

/-! W.2–W.3. Tight exchanges, exhaustion and local maximality. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F L : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {w : Fin p → ℤ}
  {D : Prices r e} {B J K : Selection p} {I S T : Selection r}

theorem Tight.refl (x : Completed A B I) : Tight A w D B I B I :=
  ⟨x,Subset.refl _,sub_self _⟩

theorem Tight.trans (t : Tight A w D B I J S) (u : Tight A w D J S K T) :
    Tight A w D B I K T := by
  have := t.exactCost
  have := u.exactCost
  unfold slack at *
  exact ⟨u.basis,Subset.trans u.sub t.sub,by unfold slack; omega⟩

def MaxTie (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (I : Selection r) (J : Selection p) (S : Selection r) : Prop :=
  Tight A w D B I J S ∧ ∀ K T, Tight A w D B I K T → S.card ≤ T.card

def Exhausted (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (J : Selection p) (S : Selection r) : Prop :=
  ∀ K T, Tight A w D J S K T → T = S

theorem MaxTie.exhausted (h : MaxTie A w D B I J S) : Exhausted A w D J S := by
  intro K T u
  exact eq_of_subset_of_card_le u.sub (h.2 _ _ (h.1.trans u))

theorem tie_blocks [Fintype L] [DecidableEq L]
    (h : Feasible A w D B I) (x : Tight A w D B I J S) (y : Tight A w D B I K T)
    (P : Partition A J K S T L) (k : L) :
    Tight A w D B I (P.next k) (P.rest k) := by
  have sub l : P.rest l ⊆ I := by
    intro i hi
    rcases mem_swapPart.mp hi with a|a
    · exact x.sub a.1
    · exact y.sub a.1
  have nn l : 0 ≤ slack w D J S (P.next l) (P.rest l) := by
    have le := h.lower (P.next l) (P.rest l) (sub l) (P.step l)
    have := D.nonneg I (P.rest l)
    have := x.exactCost
    unfold slack at *
    omega
  have eq : ∑ l, slack w D J S (P.next l) (P.rest l) = 0 := by
    unfold Partition.next Partition.rest
    rw [slack_sum]
    have := x.exactCost
    have := y.exactCost
    unfold slack at *
    omega
  have z := (sum_eq_zero_iff_of_nonneg (fun l _ => nn l)).mp eq k (mem_univ k)
  have := x.exactCost
  unfold slack at *
  exact ⟨P.step k,sub k,by unfold slack; omega⟩

theorem Feasible.two_tight (h : Feasible A w D B I) (x : Tight A w D B I K T)
    {i : Fin r} (hi : i ∈ I \ T) :
    ∃ J S, Tight A w D B I J S ∧ Augment A B I J S ∧ i ∈ I \ S := by
  obtain ⟨P⟩ := partition_exists h.basis x.basis
  let k := P.unit i
  have m : i ∈ I \ P.rest k := by
    rw [Partition.rest,sdiff_swap]
    exact mem_piece.mpr ⟨hi,rfl⟩
  have sub : P.rest k ⊆ I := by
    rw [Partition.rest,swap_of_subset _ _ x.sub]
    exact sdiff_subset
  have wth : (I \ P.rest k).card ≤ 2 := by
    rw [Partition.rest,sdiff_swap]
    have hsub : piece P.unit k (I \ T) ⊆ piece P.unit k I :=
      filter_subset_filter _ sdiff_subset
    exact (card_le_card hsub).trans ((Nat.le_add_right _ _).trans (P.width k))
  have z := card_sdiff_add_card_eq_card sub
  have a : 2*(P.next k).card + (P.rest k).card = r := (P.step k).2
  have := h.basis.2
  have := card_pos.mpr (show (I \ P.rest k).Nonempty from ⟨_,m⟩)
  exact ⟨_,_,tie_blocks h (Tight.refl h.basis) x P k,⟨P.step k,sub,by omega⟩,m⟩

theorem Feasible.exhausted_iff (h : Feasible A w D B I) :
    Exhausted A w D B I ↔
      ∀ K T, Tight A w D B I K T → ¬Augment A B I K T := by
  constructor
  · intro e K T x a
    have z := a.2.2
    simp [e K T x] at z
  · intro e K T x
    by_contra ne
    obtain ⟨i,hi,hnot⟩ := exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨x.sub,ne⟩)
    obtain ⟨J,S,hj,a,_⟩ := h.two_tight x (mem_sdiff.mpr ⟨hi,hnot⟩)
    exact e J S hj a

theorem each_unit_has_partner (h : Completed A B I) (full : Completed A K ∅)
    {i : Fin r} (hi : i ∈ I) : ∃ J S, Augment A B I J S ∧ i ∈ I \ S := by
  obtain ⟨P⟩ := partition_exists h full
  let k := P.unit i
  have pos : 0 < (piece P.unit k I).card := card_pos.mpr ⟨i,mem_piece.mpr ⟨hi,rfl⟩⟩
  have z : (piece P.unit k ∅).card = 0 := by simp [piece]
  have := P.singleton_cases h k
  have hk : k ∈ P.forward := mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine ⟨_,_,P.augment hk,?_⟩
  rw [Partition.rest,sdiff_swap,sdiff_empty]
  exact mem_piece.mpr ⟨hi,rfl⟩

namespace Prices

def same (D : Prices r e) (i j : Fin r) : Prop :=
  ∀ a, D.len a ≠ 0 → (i ∈ D.side a ↔ j ∈ D.side a)

theorem same_of_swap [DecidableEq L] {c : Fin r → L} {k : L} {i j : Fin r}
    (hs : piece c k S = {i}) (ht : piece c k T = {j})
    (z : D.between S (swapPart c k S T) = 0) : D.same i j := by
  intro a ha
  have h := zero_iff.mp z a ha
  have sp (V : Selection r) : piece c k (V ∩ D.side a) = piece c k V ∩ D.side a := by
    ext u
    simp only [mem_piece,mem_inter]
    tauto
  have sw : swapPart c k S T ∩ D.side a =
      swapPart c k (S ∩ D.side a) (T ∩ D.side a) := by
    ext u
    simp only [mem_swapPart,mem_inter]
    tauto
  have count := card_swap c k (S ∩ D.side a) (T ∩ D.side a)
  rw [sp,sp,hs,ht] at count
  unfold parity at h
  rw [sw] at h
  by_cases x : i ∈ D.side a <;> by_cases y : j ∈ D.side a <;>
    simp [x,y] at count ⊢ <;> omega

end Prices

/-- A maximum-removal tie simultaneously maximizes removal in every
union of positions (including a position left with two singletons). -/
theorem MaxTie.local_minimum (x : MaxTie A w D B I J S)
    (h : Feasible A w D B I) (y : Tight A w D B I K T)
    (R : Selection r) (closed : ∀ i j, D.same i j → i ∈ R → j ∈ R) :
    (S ∩ R).card ≤ (T ∩ R).card := by
  obtain ⟨P⟩ := partition_exists x.1.basis y.basis
  rw [← sum_piece_card P.unit (S ∩ R),← sum_piece_card P.unit (T ∩ R)]
  apply sum_le_sum
  intro k _
  have u := tie_blocks h x.1 y P k
  have le : S.card ≤ (swapPart P.unit k S T).card := x.2 _ _ u
  have eq := card_swap P.unit k S T
  have width := P.width k
  have cap : (piece P.unit k S).card = 0 ∨
      (piece P.unit k S).card = 1 ∧ (piece P.unit k T).card = 1 := by omega
  have eqR (Y : Selection r) : piece P.unit k (Y ∩ R) = piece P.unit k Y ∩ R := by
    ext i
    simp only [mem_piece,mem_inter]
    tauto
  rw [eqR,eqR]
  rcases cap with z | ⟨l,m⟩
  · simp [card_eq_zero.mp z]
  obtain ⟨i,hi⟩ := card_eq_one.mp l
  obtain ⟨j,hj⟩ := card_eq_one.mp m
  have z := h.tight_zero x.1
  have zz : D.between S (swapPart P.unit k S T) = 0 :=
    (Prices.replace_start z _).symm.trans (h.tight_zero u)
  have rel := Prices.same_of_swap hi hj zz
  rw [hi,hj]
  by_cases ri : i ∈ R
  · simp [ri,closed i j rel ri]
  · simp [ri]

end NR53
