import GeneralMatching.Progress.Incoming

/-! 補題 7 の第二の評価、式 (8)。分解上の割当ての交換補題で結ぶ。 -/
namespace GM
open Finset Marks Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R H J N S U W T E : Nodes}
  {L : ℕ} {x f t t' : ℕ → ℕ} {c y b r : ℕ → Money} {i j u v e : ℕ} {m m' : Market}
  {g : Ends}

namespace Play
variable (h : Play F G K R N m c y L t b r x)
include h

variable (us : U ⊆ F.frontier (newcomers F y b r))
  (ws : W ⊆ F.frontier (newcomers F y b r))
  (pos : ∀ i ∈ U, 0 < offers F G N L t x b i)
  (ad : Neighbors (nextGraph F G y b r) (nextEdges F G c y b r) U W)

include us ws pos ad

theorem on_piece (hi : i ∈ F.R) :
    let B := exposed F y b r i
    flow F G x (side F (B ∩ W)) (side F (U∩F.R)) + 2*L*(B ∩ (U\F.R)).card ≤
      2*L*(B ∩ W).card := by
  intro B
  rcases (B ∩ (U\F.R)).eq_empty_or_nonempty with e|hne
  · rw [e,card_empty,Nat.mul_zero,add_zero]
    exact h.at_most (inter_subset_right.trans ws) _
  obtain ⟨v,hv⟩ := hne
  obtain ⟨vh,vn⟩ := mem_inter.mp hv
  obtain ⟨vu,vr⟩ := mem_sdiff.mp vn
  obtain ⟨hz,hn⟩ := h.new_offer hi vh vr (pos _ vu)
  have large : 2 ≤ B.card := by
    rw [show B = F.C i by unfold B; rw [h.same_block hz,block,if_pos hn]]
    exact (show 2 ≤ 3 by decide).trans (h.odd.large _ (h.stage.branch hn))
  have eq : ∀ j ∈ B, Paired (nextGraph F G y b r) (nextEdges F G c y b r) (B.erase j) :=
    fun _ hj => h.expose_pairs (F.roots hi) (h.quiet hi (mem_still.mp hz).2.2).frozen hj
  have more := ad.odd large eq ⟨v,mem_inter.mpr ⟨vh,vu⟩⟩
  have few := card_le_card (show B ∩ (U\F.R) ⊆ B ∩ U from inter_subset_inter Subset.rfl sdiff_subset)
  have cost := Nat.mul_le_mul_left (2*L) more
  have pay := Nat.mul_le_mul_left (2*L) few
  rw [Nat.mul_add,Nat.mul_one] at cost
  have sub : side F (B∩W) ⊆ F.D i := by
    intro u hu
    obtain ⟨a,ha,hm⟩ := mem_biUnion.mp hu
    exact Tree.descend (F.roots hi) (Tree.mem_exposed.mp (mem_inter.mp ha).1).1 hm
  have claims : U∩F.R ⊆ upSet F b ∪ m.D := by
    intro a ha
    obtain ⟨u,r⟩ := mem_inter.mp ha
    exact mem_union.mpr (h.old_offer r (us u) (pos a u))
  have le := h.to_still inter_subset_right claims hz hn
  have small : flow F G x (side F (B ∩ W)) (side F (U∩F.R)) ≤ 2*L :=
    (traffic.mono sub Subset.rfl).trans le
  omega

theorem capacity_new :
    flow F G x (side F W) (side F (U∩F.R)) + 2*L*(U\F.R).card ≤ 2*L*W.card := by
  have part : Parts (F.frontier (newcomers F y b r)) F.R (exposed F y b r) := h.keep.roots
  have cut := part.localize ws
  have pieces := (h.keep.parts.of_subset ws).group cut
  have total := sum_le_sum (s:=F.R) (fun _ hi => h.on_piece us ws pos ad hi)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at total
  rw [(part.localize (sdiff_subset.trans us)).card,cut.card]
  unfold side
  rw [flow_parts pieces]
  exact total

theorem second_estimate : L*U.card ≤ L*W.card + 2*G.V.card := by
  have le := h.capacity_new us ws pos ad
  rw [h.neighbors_all us ad] at le
  have low := h.demand (S:=U∩F.R) inter_subset_right
  rw [←card_sdiff_add_card_inter U F.R,Nat.mul_add]
  simp only [Nat.mul_assoc] at low le
  omega

omit us ws pos ad in
theorem sparse
    (p : Region (nextGraph F G y b r) (F.frontier (newcomers F y b r)) (nextEdges F G c y b r) m')
    (k : Retained m' L (offers F G N L t x b) t') : sparseMarks G m' L t' := by
  obtain ⟨f,J,a,hj,eq⟩ := Assign.few m'.feasible (spots_sub m' t')
  obtain ⟨U,sub,card,hu,hit⟩ := p.singles hj
  have ht := h.second_estimate sub (nbr_sub.trans p.left)
    (fun i hi => (hu _ hi).2.trans_le (k.below _ (hu _ hi).1)) hit
  rw [card,←eq,Nat.mul_add] at ht
  unfold Market.R at ht
  exact ⟨f,a,by omega⟩

end Play
end
end GM
