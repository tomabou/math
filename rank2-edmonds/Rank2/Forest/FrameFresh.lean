import Rank2.Forest.FramePadCode

/-! Only the changed labels can cause a new request for a column.
Padding a zero row introduces a unit label, with no column request. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame
open Matrix Code Run Program
open scoped Classical

variable {I J D N K : Type} [Fintype I] [Fintype D] [Fintype N]
    [DecidableEq J] {E : I ⊕ D ≃ N} {L : Labels I J} {G : Labels N J} {r : ℕ}

def columns (L : Labels I J) : Finset J :=
  Finset.univ.image (pos L)

theorem column_iff {j : J} : j ∈ columns L ↔ ∃ i, L i = Sum.inl j := by
  simp only [columns,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,label_pos L i⟩
  · rintro ⟨i,hi⟩
    let t : RealSlot L := ⟨i,by rw [hi]; rfl⟩
    exact ⟨t,Sum.inl.inj ((label_pos L t).symm.trans hi)⟩

theorem columns_count (L : Labels I J) : (columns L).card ≤ Fintype.card I :=
  Finset.card_image_le.trans ((Finset.card_univ).le.trans (count_le _))

omit [Fintype D] in
theorem Padding.old_columns {j : J} (h : j ∈ columns (names E L)) : j ∈ columns L := by
  obtain ⟨n,hn⟩ := column_iff.mp h
  simp only [names,remap] at hn
  cases h' : E.symm n with
  | inr d => simp [h',lift] at hn
  | inl i =>
    refine column_iff.mpr ⟨i,?_⟩
    simp only [h',lift] at hn
    cases e : L i <;> simp [e] at hn ⊢
    exact hn

theorem Changes.fresh {L L' : Labels I J} (h : Changes L L' r) :
    (columns L' \ columns L).card ≤ r := by
  obtain ⟨S,hs,he⟩ := h
  let T := Finset.univ.filter fun i : RealSlot L' => i.val ∈ S
  have ht : columns L' \ columns L ⊆ T.image (pos L') := by
    intro j hj
    obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact by_contra fun hi => hn (column_iff.mpr ⟨i.val,(he _ hi).trans (label_pos _ i)⟩)
  have hu : T.card ≤ S.card := Finset.card_le_card_of_injOn Subtype.val
    (fun _ hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Subtype.ext h)
  exact (Finset.card_le_card ht).trans (Finset.card_image_le.trans (hu.trans hs))

omit [Fintype D] in
theorem Padding.fresh (h : Changes (names E L) G r) :
    (columns G \ columns L).card ≤ r := by
  refine (Finset.card_le_card ?_).trans h.fresh
  intro j hj
  obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hj
  exact Finset.mem_sdiff.mpr ⟨hh,fun he => hn (old_columns he)⟩

end Rank2.Forest.Frame
