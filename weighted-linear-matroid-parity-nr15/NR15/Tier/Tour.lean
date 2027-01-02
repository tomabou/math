import NR15.Tier.Bridges

/-! Hamming cost of all bridges, charged to the light children. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Merge
open Finset
variable {C E I : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  [DecidableEq I] [Nonempty E] [Nonempty C]
  (m : Merge C E I)

omit [Nonempty E] [Nonempty C] in
theorem weight (K : Finset I) :
    (m.root ∩ K).card = ∑ c, (m.block c ∩ K).card := by
  have e : m.root ∩ K = univ.biUnion (fun c => m.block c ∩ K) := by
    ext i
    simp [root,exists_and_right]
  rw [e]
  apply card_biUnion
  exact fun c _ d _ n => (m.sep c d n).mono inter_subset_left inter_subset_left

theorem charge (K : Finset I) (z : C) (heavy : ∀ c, (m.block c).card ≤ (m.block z).card) :
    (∑ c, (m.block c ∩ K).card * (Nat.log 2 (m.block c).card + 1)) +
      (∑ c ∈ univ.erase z, (m.block c ∩ K).card) ≤
      (m.root ∩ K).card * (Nat.log 2 m.root.card + 1) := by
  have sub (c : C) : m.block c ⊆ m.root := subset_biUnion_of_mem m.block (mem_univ c)
  have e : ∑ c ∈ univ.erase z, (m.block c ∩ K).card =
      ∑ c, if c ≠ z then (m.block c ∩ K).card else 0 := by
    rw [← sum_filter]
    rw [show univ.filter (fun c => c ≠ z) = univ.erase z by ext; simp]
  rw [m.weight,Finset.sum_mul,e,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have l := Nat.log_mono_right (b := 2) (card_le_card (sub c))
  by_cases h : c = z
  · rw [ite_eq_right (not_not.mpr h),add_zero]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right l _)
  rw [ite_eq_left h,← Nat.mul_succ]
  apply Nat.mul_le_mul_left
  apply Nat.succ_le_succ
  have pos := card_pos.mpr (show (m.block c).Nonempty from
    ⟨m.geometry.anchor c,m.geometry.inside c⟩)
  have q : (m.block c).card * 2 ≤ m.root.card := by
    rw [Nat.mul_two]
    exact (Nat.add_le_add_left (heavy c) _).trans
      ((card_union_of_disjoint (m.sep c z h)).symm.trans_le
        (card_le_card (union_subset (sub c) (sub z))))
  rw [← Nat.log_mul_base Nat.one_lt_two pos.ne'] <;> exact Nat.log_mono_right q

theorem routes (h : ∀ c, Route (m.block c) (m.labels c)) : Route m.root m.combined := by
  intro K
  obtain ⟨z,_,heavy⟩ := exists_max_image univ (fun c => (m.block c).card) univ_nonempty
  choose graph conn cost using fun c => h c K
  choose extra bound link using fun c => m.mirrors c K
  let A := univ.biUnion graph
  let B := (univ.erase z).image extra
  refine ⟨A ∪ B,?_,?_⟩
  · intro f hf
    apply m.connect_all z f
    · exact fun c => conn c f (fun e he => hf e (mem_union_left _ (mem_biUnion.mpr
        ⟨c,mem_univ _,he⟩)))
    · exact fun c n => link c f (hf _ (mem_union_right _ (mem_image_of_mem _
        (mem_erase.mpr ⟨n,mem_univ _⟩))))
  · apply le_trans (union_cost _ _ _)
    apply le_trans _ (m.charge K z (fun c => heavy c (mem_univ _)))
    apply Nat.add_le_add
    · exact (join_cost univ graph _).trans (sum_le_sum (fun c _ => cost c))
    · exact (image_cost (univ.erase z) extra _).trans (sum_le_sum (fun c _ => bound c))

end NR15.Tier.Incidence.Merge
