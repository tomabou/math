import GeneralMatching.Progress.First

/-! 一点成分と隣接集合。開いた奇閉路では、非空な独立集合の隣が一点以上多い。 -/
namespace GM
open Finset Marks Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R H J N S U W T E : Nodes}
  {L : ℕ} {x f t t' : ℕ → ℕ} {c y b r : ℕ → Money} {i j u v e : ℕ} {m m' : Market}
  {g : Ends}

def Neighbors (g : Ends) (E U W : Nodes) :=
  Disjoint U W ∧ ∀ i ∈ U, ∀ j, i ≠ j → g.adj E i j → j ∈ W

theorem Neighbors.odd (h : Neighbors g E U W) (many : 2 ≤ S.card)
    (all : ∀ i ∈ S, Paired g E (S.erase i)) (pos : (S ∩ U).Nonempty) :
    (S ∩ U).card + 1 ≤ (S ∩ W).card := by
  have count (i) (hi : i ∈ S) : (S.erase i ∩ U).card ≤ (S ∩ W).card :=
    (all i hi).adj_card U (S∩W) fun a ha b hb ne adj =>
      mem_inter.mpr ⟨(mem_erase.mp hb).2,h.2 _ ha _ ne adj⟩
  obtain ⟨a,ha⟩ := pos
  obtain ⟨as',au⟩ := mem_inter.mp ha
  have two : 0 < (S.erase a).card := by rw [card_erase_of_mem as']; omega
  obtain ⟨b,hb⟩ := card_pos.mp two
  have hit : 0 < (S∩W).card := lt_of_lt_of_le (card_pos.mpr
    ⟨a,mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hb).1.symm,as'⟩,au⟩⟩)
    (count b (mem_erase.mp hb).2)
  obtain ⟨i,hi⟩ := card_pos.mp hit
  obtain ⟨is',iw⟩ := mem_inter.mp hi
  have small : S ∩ U ⊆ S.erase i :=
    fun j hj => mem_erase.mpr ⟨fun he => disjoint_left.mp h.1 (mem_inter.mp hj).2
      (he.symm ▸ iw),(mem_inter.mp hj).1⟩
  have card := (all i is').adj_card (S∩U) ((S∩W).erase i) fun a ha b hb ne adj =>
    mem_erase.mpr ⟨(mem_erase.mp hb).1,mem_inter.mpr ⟨(mem_erase.mp hb).2,
      h.2 _ (mem_inter.mp ha).2 _ ne adj⟩⟩
  rw [inter_eq_right.mpr small,card_erase_of_mem hi] at card
  omega

theorem Region.singles (p : Region g S E m) (hj : J ⊆ spots m t) :
    ∃ U ⊆ S, U.card = J.card ∧ (∀ v ∈ U, v ∈ m.V ∧ 0 < t v) ∧
      Neighbors g E U (nbr m.A m.R J) := by
  let U := J.biUnion m.members
  have sj := hj.trans (spots_sub m t)
  have sub : U ⊆ m.V := m.parts.bi_sub sj
  have one (v) (hv : v ∈ U) :
      m.c v ∈ J ∧ m.members (m.c v) = {v} := by
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    obtain ⟨a,rfl⟩ := Market.mem_members.mp hv
    have eq := (mem_spots.mp (hj hi)).2.1
    exact ⟨hi,(eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (Market.mem_members.mpr ⟨a,rfl⟩)) (by rw [eq,card_singleton])).symm⟩
  refine ⟨U,sub.trans p.right,?_,?_,Disjoint.mono sub nbr_sub p.dis.symm,?_⟩
  · rw [(m.parts.of_subset sj).card]
    simpa using sum_congr (s₁:=J) (s₂:=J) (f:=fun i => (m.members i).card)
      (g:=fun _ => 1) rfl (fun i hi => (mem_spots.mp (hj hi)).2.1)
  · intro i hi
    have pos := (mem_spots.mp (hj (one i hi).1)).2.2
    change 0 < ∑ j ∈ m.members (m.c i), t j at pos
    rw [(one _ hi).2,sum_singleton] at pos
    exact ⟨sub hi,pos⟩
  · intro i hi j ne a
    obtain ⟨hc,eq⟩ := one i hi
    rcases p.wall i (sub hi) j a with h|h
    · have hj := Market.mem_members.mpr h
      rw [eq] at hj
      exact (ne (mem_singleton.mp hj).symm).elim
    · exact mem_nbr.mpr ⟨h.1,_,hc,h.2⟩

end
end GM
