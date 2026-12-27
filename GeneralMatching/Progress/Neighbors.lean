import GeneralMatching.Progress.Deficit

/-! マッチングによる隣接点数と、容量を使い切る集合の判定。 -/
namespace GM
open Finset Marks Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R H J N S U W T E : Nodes}
  {L : ℕ} {x f t t' : ℕ → ℕ} {c y b r : ℕ → Money} {i j u v e : ℕ} {m m' : Market}
  {g : Ends}

theorem Paired.adj_card (h : Paired g E S) (U W : Nodes)
    (a : ∀ i ∈ U, ∀ j ∈ S, i ≠ j → g.adj E i j → j ∈ W) :
    (S∩U).card ≤ W.card := by
  have single (i j : ℕ) (hj : j ∈ S) (ne : i ≠ j) (e : g.adj E i j) :
      unit U i ≤ unit W j := by
    by_cases hi : i ∈ U
    · simp [unit,hi,a _ hi _ hj ne e]
    · rw [unit,if_neg hi,unit]; split <;> decide
  obtain ⟨M,p,onM⟩ := h
  suffices ((S ∩ U).card : ℤ) ≤ (S ∩ W).card by
    have q : (S ∩ U).card ≤ (S ∩ W).card := by exact_mod_cast this
    exact q.trans (card_le_card inter_subset_right)
  rw [←unit_sum_eq,←unit_sum_eq,←p.sum,←p.sum]
  refine sum_le_sum fun e he => ?_
  have hm := List.mem_toFinset.mp he
  have ne := p.out hm
  have ad : g.adj E (g.a e) (g.b e) := ⟨e,onM _ hm,.inl ⟨rfl,rfl⟩⟩
  rw [add_comm (unit W _)]
  exact add_le_add (single _ _ (p.right hm) ne ad) (single _ _ (p.left hm) (Ne.symm ne) ad.symm)

theorem Paired.neighbors (h : Paired g E (S\T)) (sub : U ⊆ S)
    (a : ∀ i ∈ U, ∀ j ∈ S, i ≠ j → g.adj E i j → j ∈ W) :
    U.card ≤ W.card + (T ∩ U).card := by
  have bound := h.adj_card U W (fun i hi j hj => a i hi j (mem_sdiff.mp hj).1)
  have eq : (S\T)∩U = U\T := by
    ext i; simp only [mem_sdiff,mem_inter]
    have : i ∈ U → i ∈ S := fun t => sub t
    tauto
  rw [eq] at bound
  rw [inter_comm,← card_sdiff_add_card_inter U T]
  exact Nat.add_le_add_right bound _

theorem traffic.full {d : Dart} (all : load g E x S ≤ traffic g E x S T)
    (hd : d ∈ darts E) (hs : g.tail d ∈ S) (hx : 0 < mass x d) : g.head d ∈ T := by
  have a := le_antisymm traffic.le all
  rw [traffic,load,sum_filter,sum_filter] at a
  rw [sum_eq_sum_iff_of_le (by intro i _; split_ifs <;> first | omega | tauto)] at a
  by_contra hn
  have e := a d hd
  simp [hn,hs] at e
  omega

theorem flow_union (F : Tree) (G : Network) (x : ℕ → ℕ) (U : Nodes) (dis : Disjoint S T) :
    flow F G x (S∪T) U = flow F G x S U + flow F G x T U := traffic.union _ _ _ _ dis

namespace Play
variable (h : Play F G K R N m c y L t b r x)
include h

theorem demand (hs : S ⊆ F.R) :
    2*L*S.card ≤ load G.toEnds (outsideSet F G) x (side F S) + 4*G.V.card := by
  rw [side_volume hs,show 2*L*S.card = ∑ _ ∈ S, 2*L by simp [Nat.mul_comm]]
  have low := sum_le_sum (s:=S) (fun _ hi => h.lower _ (hs hi))
  rw [sum_add_distrib,←mul_sum S (weight F N t)] at low
  have total := (sum_le_sum_of_subset (f:=weight F N t) hs).trans h.total_weight
  omega

theorem old_spare (hi : i ∈ m.A) (hz : r i = 0) : volume F G x i ≤ 2*L := by
  have ha := F.roots (h.stage.left hi)
  apply h.spare i ha
  by_cases hl : i ∈ F.leaves
  · exact Or.inl hl
  have hb := Tree.mem_branch.mpr ⟨ha,hl⟩
  rw [hz]
  exact Or.inr (lt_of_le_of_ne (h.dual.sign i hb)
    (fun eq => h.stage.new_old hi ((h.zero i hb).mp eq.symm)))

theorem left_down (hi : i ∈ m.A) (hq : i ∈ downSet F G L b x) :
    volume F G x i ≤ fromP F G b x i := by
  have ha := F.roots (h.stage.left hi)
  rcases (h.dec _ ha).eq_or_lt with e|e
  · exact (h.old_spare hi e.symm).trans (mem_downSet.mp hq).2.2
  · exact (h.from_positive ha e).ge

theorem right_link (he : e ∈ outsideSet F G) (hx : 0 < x e) (a : G.toEnds.joins u e v)
    (hu : F.top u ∈ m.D \ upSet F b) (hv : F.top v ∉ upSet F b) : F.top v ∈ m.A := by
  have hr := h.old_edge he hx a (mem_sdiff.mp hu).2 hv
  have k := a.rename F.top
  exact h.stage.touch _ (mem_sdiff.mp hu).1 _ ⟨_,hr,k⟩ (k.out (mem_outside.mp he).2)

end Play
end
end GM
