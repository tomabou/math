import GeneralMatching.Progress.Singles

/-! 印の残る新根から出る量を、旧根ごとに行き先へ割り振る。 -/
namespace GM
open Finset Marks Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R H J N S U W T E : Nodes}
  {L : ℕ} {x f t t' : ℕ → ℕ} {c y b r : ℕ → Money} {i j u v e : ℕ} {m m' : Market}
  {g : Ends}

namespace Play
variable (h : Play F G K R N m c y L t b r x)
include h

theorem in_offer (hi : i ∈ F.R) (hv : v ∈ exposed F y b r i)
    (pos : 0 < offers F G N L t x b v) :
    (i = v ∧ i ∈ upSet F b) ∨ (i ∈ still F G L b x ∧ i ∈ m.D ∧ v ∈ block F N i) := by
  have eq := Tree.top_eq hi (Tree.mem_exposed.mp hv).1
  by_cases hp : v ∈ upSet F b
  · have he := eq.symm.trans (Tree.own (mem_upSet.mp hp).1)
    exact Or.inl ⟨he,he.symm ▸ hp⟩
  rw [offers,tentative,if_neg hp,eq] at pos
  split at pos
  · next hz =>
    rw [h.same_block hz] at hv
    have hm : v ∈ m.V := by
      by_contra hn
      rw [h.marks.outside _ hn] at pos
      exact lt_irrefl _ pos
    exact Or.inr ⟨hz,h.stage.actual hi hv hm,hv⟩
  · exact (lt_irrefl _ pos).elim

theorem old_offer (hi : i ∈ F.R) (ht : i ∈ F.frontier (newcomers F y b r))
    (pos : 0 < offers F G N L t x b i) :
    i ∈ upSet F b ∨ i ∈ m.D := by
  have hv : i ∈ exposed F y b r i := Tree.mem_exposed.mpr ⟨F.self _ (F.roots hi),ht⟩
  exact (h.in_offer hi hv pos).imp And.right (fun e => e.2.1)

theorem new_offer (hi : i ∈ F.R) (hv : v ∈ exposed F y b r i)
    (new : v ∉ F.R) (pos : 0 < offers F G N L t x b v) :
    i ∈ still F G L b x ∧ i ∈ N := by
  rcases h.in_offer hi hv pos with ⟨rfl,_⟩|⟨hz,_,hm⟩
  · exact (new hi).elim
  refine ⟨hz,?_⟩
  by_contra hn
  rw [block,if_neg hn] at hm
  exact new ((mem_singleton.mp hm).symm ▸ hi)

theorem to_still (hs : S ⊆ F.R) (hh : S ⊆ upSet F b ∪ m.D)
    (hz : i ∈ still F G L b x) (hn : i ∈ N) :
    flow F G x (F.D i) (side F S) ≤ 2*L := by
  obtain ⟨hi,hp,hq⟩ := mem_still.mp hz
  have le : fromP F G b x i < 2*L := lt_of_not_ge (fun a => hq (mem_downSet.mpr ⟨hi,hp,a⟩))
  apply le_trans _ le.le
  apply traffic.restrict
  intro d hd hu hv hx
  have he := mem_darts.mp hd
  have up : F.top (G.head d) ∈ upSet F b := by
    rcases mem_union.mp (hh (side_top hs hv)) with a|a
    · exact a
    by_contra np
    have bb : F.top (G.tail d) ∈ m.D \ upSet F b := by
      rw [Tree.top_eq hi hu]; exact mem_sdiff.mpr ⟨h.stage.new hn,hp⟩
    exact disjoint_left.mp h.stage.apart (h.right_link he hx (G.toEnds.joins_dart d) bb np) a
  exact ⟨hu,side_of (side_in hs hv) up⟩

theorem neighbors_all (us : U ⊆ F.frontier (newcomers F y b r))
    (ad : Neighbors (nextGraph F G y b r) (nextEdges F G c y b r) U W) :
    flow F G x (side F W) (side F (U∩F.R)) =
      load G.toEnds (outsideSet F G) x (side F (U∩F.R)) := by
  rw [flow_symm]
  apply traffic.all
  intro d hd hu hx
  have he := mem_darts.mp hd
  have a := G.toEnds.joins_dart d
  have sub : U∩F.R ⊆ h.keep.prune.R := inter_subset_left.trans us
  have b := (h.restrict h.keep).ends (outside_sub _ _ he)
  have top : h.keep.prune.top (G.tail d) ∈ U := (mem_inter.mp (side_top sub hu)).1
  have ne := (a.rename h.keep.prune.top).out (h.keep.external b.1 b.2 (mem_outside.mp he).2)
  exact side_of (F:=h.keep.prune) (a.both b).2
    (ad.2 _ top _ ne ⟨_,h.active_record he hx,a.rename _⟩)

theorem at_most (sw : W ⊆ F.frontier (newcomers F y b r)) (T : Nodes) :
    flow F G x (side F W) T ≤ 2*L*W.card := by
  apply le_trans traffic.le
  rw [side,load_parts (h.keep.parts.of_subset sw)]
  have le (i) (hi : i ∈ W) : volume F G x i ≤ 2*L :=
    h.kept_load ((F.frontier_sub _) (sw hi))
  simpa [Nat.mul_comm,volume] using sum_le_card_nsmul W (volume F G x) (2*L) le

end Play
end
end GM
