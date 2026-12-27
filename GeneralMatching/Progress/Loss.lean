import GeneralMatching.Progress.Play

/-! 仮の印と旧印の差を、二つの空き割当てで抑える。 -/
namespace GM
open Finset Marks Move
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {R H J N P Z S : Nodes}
  {L n : ℕ} {x w f t : ℕ → ℕ} {c y b r : ℕ → Money} {i j e : ℕ} {m : Market}

theorem filtered_sum (sub : S ⊆ J) (a : ℕ → ℕ) :
    ∑ i ∈ J, slice S a i = ∑ i ∈ S, a i := by
  unfold slice
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]

namespace Play
variable (h : Play F G K R N m c y L t b r x)
include h

theorem loss_old (J : Nodes) :
    ∃ U ⊆ F.R, Paired (upper F G.toEnds) R (F.R\U) ∧ U.card = m.deficit ∧
      ∑ i ∈ J ∩ F.R, carried F N t i ≤ L*(U∩J).card := by
  obtain ⟨a,ok,le⟩ := h.marks.room.free h.width (H:=J ∩ m.D) inter_subset_right
  refine ⟨vacant m.A m.D a,vacant_sub.trans h.stage.right,h.stage.pair ok,Market.vacant_card ok,?_⟩
  have sub : J∩m.D ⊆ J∩F.R := inter_subset_inter Subset.rfl h.stage.right
  rw [←sum_subset sub (f:=carried F N t) (fun i hi hn =>
    h.stage.unused h.marks (mem_inter.mp hi).2
      (fun e => hn (mem_inter.mpr ⟨(mem_inter.mp hi).1,e⟩))),
      sum_congr rfl (fun i hi => h.stage.group_value t (mem_inter.mp hi).2)]
  exact le.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter Subset.rfl inter_subset_left)))

theorem loss_point (H : Nodes) (hi : i ∈ F.R) :
    carried F N t i + slice (upSet F b) (bonus F N t) i ≤
    (∑ v ∈ exposed F y b r i, slice H (offers F G N L t x b) v) +
    slice ((downSet F G L b x ∪ hit F G L x y b r H) ∩ F.R) (carried F N t) i +
    slice (upSet F b \ H) (weight F N t) i := by
  by_cases hp : i ∈ upSet F b
  · have z : exposed F y b r i = {i} := h.keep.stays (h.up_front hp)
    rw [z,sum_singleton,slice,if_pos hp]
    change weight F N t i ≤ _ 
    by_cases hg : i ∈ H
    · rw [slice,if_pos hg,up_offer hp]
      omega
    · have e : i ∈ upSet F b \ H := mem_sdiff.mpr ⟨hp,hg⟩
      rw [show slice (upSet F b \ H) (weight F N t) i = weight F N t i from if_pos e]
      exact Nat.le_add_left ..
  rw [slice,if_neg hp,add_zero]
  by_cases bad : i ∈ downSet F G L b x ∪ hit F G L x y b r H
  · have z : slice ((downSet F G L b x ∪ hit F G L x y b r H) ∩ F.R) (carried F N t) i =
        carried F N t i := if_pos (mem_inter.mpr ⟨bad,hi⟩)
    rw [z]; omega
  have hs := mem_still.mpr ⟨hi,hp,show i ∉ downSet F G L b x from fun e => bad (mem_union_left _ e)⟩
  have inside (v) (hv : v ∈ exposed F y b r i) : v ∈ H :=
    by_contra fun hn => bad (mem_union_right _ (mem_hit.mpr ⟨hs,v,hv,hn⟩))
  have eq : (∑ v ∈ exposed F y b r i, slice H (offers F G N L t x b) v) = carried F N t i := by
    unfold carried
    rw [←h.same_block hs]
    apply sum_congr rfl
    intro v hv
    rw [slice,if_pos (inside v hv)]
    exact still_offer hs ((h.same_block hs) ▸ hv)
  rw [eq]; omega

theorem loss (hs : H ⊆ F.frontier (newcomers F y b r)) :
    (∑ j ∈ m.V, t j) + awards F N t b ≤
    (∑ v ∈ H, offers F G N L t x b v) +
    (∑ i ∈ (downSet F G L b x ∪ hit F G L x y b r H) ∩ F.R, carried F N t i) +
    (∑ i ∈ upSet F b \ H, weight F N t i) := by
  have le := sum_le_sum fun _ hi => h.loss_point H hi
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    filtered_sum (up_sub ..),filtered_sum inter_subset_right,
    filtered_sum (sdiff_subset.trans (up_sub ..)),h.stage.carried_total h.marks] at le
  rw [←filtered_sum hs, newcomers, h.keep.roots.sum]
  exact le

end Play
end
end GM
