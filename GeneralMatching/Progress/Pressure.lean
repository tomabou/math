import GeneralMatching.Progress.Classes

/-! 正の減少を受けた枝に正の量で接続できるのは P だけである。 -/
namespace GM
open Finset Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R : Nodes} {L : ℕ} {x : ℕ → ℕ}
  {c y b r : ℕ → Money} {i j a d e u v : ℕ} {g : Ends}

theorem steady.frozen (hs : steady F r i) : Frozen F r i := fun _ hm _ => hs _ hm

theorem steady.height (hi : i ∈ F.R) (hs : steady F r i) (hv : v ∈ F.D i) :
    F.height r v = 0 := by
  apply sum_eq_zero
  intro j hj
  obtain ⟨hj,hm⟩ := Tree.mem_anc.mp hj
  have ht := (Tree.same hj hm).symm.trans (Tree.top_eq hi hv)
  exact hs _ (ht ▸ Tree.located hj)

theorem steady.delta (hi : i ∈ F.R) (hs : steady F r i) (hv : v ∈ F.D i) (b : ℕ → Money) :
    GM.delta F b r v = b i := by
  rw [GM.delta,Tree.top_eq hi hv,hs.height hi hv,sub_zero]

theorem Ends.joins.out (h : g.joins u e v) (ho : g.out e) : u ≠ v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ho
  · exact Ne.symm ho

theorem Ends.joins.both {S : Nodes} (h : g.joins u e v) (b : g.a e ∈ S ∧ g.b e ∈ S) :
    u ∈ S ∧ v ∈ S := h.elim (fun t => ⟨t.1 ▸ b.1,t.2 ▸ b.2⟩) (fun t => ⟨t.1 ▸ b.2,t.2 ▸ b.1⟩)

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem up_steady (hi : i ∈ upSet F b) : steady F r i :=
  fun _ hj => h.fixed (mem_upSet.mp hi).1 (mem_upSet.mp hi).2 hj

theorem up_kept (hi : i ∈ upSet F b) : i ∈ newcomers F y b r := by
  obtain ⟨hr,hb⟩ := mem_upSet.mp hi
  have ha := F.roots hr
  refine mem_kept.mpr ⟨ha,or_iff_not_imp_left.mpr (fun hn => ?_)⟩
  have hz := h.fixed hr hb (F.self _ ha)
  rw [updated,adjust,slice,if_pos hr,hz,sub_zero]
  exact add_pos_of_nonneg_of_pos (h.dual.sign i (Tree.mem_branch.mpr ⟨ha,hn⟩)) hb

theorem up_front (hi : i ∈ upSet F b) : i ∈ F.frontier (newcomers F y b r) :=
  h.keep.root (h.up_kept hi) (mem_upSet.mp hi).1

theorem no_rise (hi : i ∈ F.R) (hn : i ∉ upSet F b) : b i = 0 :=
  le_antisymm (not_lt.mp (fun hb => hn (mem_upSet.mpr ⟨hi,hb⟩))) (h.inc _ hi)

theorem height_nonneg (v : ℕ) : 0 ≤ F.height r v :=
  sum_nonneg fun _ hj => h.dec _ (Tree.mem_anc.mp hj).1

theorem low (hv : v ∈ F.I) (hn : F.top v ∉ upSet F b) : delta F b r v ≤ 0 := by
  rw [delta,h.no_rise (Tree.index hv) hn]
  exact sub_nonpos.mpr (h.height_nonneg v)

theorem strict_drop (hi : i ∈ F.I) (hv : v ∈ F.D i) (hpos : 0 < r i) :
    delta F b r v < 0 := by
  have ht := Tree.index hi
  have hn : F.top i ∉ upSet F b := fun hp => hpos.ne' (h.up_steady hp _ (Tree.located hi))
  rw [delta,Tree.same hi hv,h.no_rise ht hn,sub_neg]
  exact sum_pos' (fun _ hj => h.dec _ (Tree.mem_anc.mp hj).1) ⟨i,Tree.mem_anc.mpr ⟨hi,hv⟩,hpos⟩

theorem tight_sum (he : e ∈ outsideSet F G)
    (ht : Tight F G.toEnds c (updated F y b r) e) (a : G.toEnds.joins u e v) :
    delta F b r u + delta F b r v = slack F G.toEnds c y e := by
  obtain ⟨hu,hv⟩ := h.ends (outside_sub _ _ he)
  rw [Tight,updated_sum,outside_delta hu hv (mem_outside.mp he).2,a.eval,add_comm,
    ←eq_sub_iff_add_eq] at ht
  exact ht

theorem nonneg (he : e ∈ outsideSet F G) (hx : 0 < x e) (a : G.toEnds.joins u e v) :
    0 ≤ delta F b r u + delta F b r v := by
  rw [h.tight_sum he (h.active _ he hx) a]
  exact sub_nonneg.mpr (h.dual.feasible _ (outside_sub _ _ he))

theorem sends (he : e ∈ outsideSet F G) (hx : 0 < x e) (a : G.toEnds.joins u e v)
    (fall : delta F b r u < 0) : F.top v ∈ upSet F b := by
  have hv := (a.both (h.ends (outside_sub _ _ he))).2
  exact by_contra fun hn => (h.nonneg he hx a).not_gt (add_neg_of_neg_of_nonpos fall (h.low hv hn))

theorem from_positive (hi : i ∈ F.I) (hpos : 0 < r i) :
    fromP F G b x i = volume F G x i := by
  apply traffic.all
  intro d hd hu hx
  have he := mem_darts.mp hd
  have a := G.toEnds.joins_dart d
  exact side_of (a.both (h.ends (outside_sub _ _ he))).2
    (h.sends he hx a (h.strict_drop hi hu hpos))

theorem down_of_drop (hi : i ∈ F.R) (hj : j ∈ F.D i) (pos : 0 < r j) :
    i ∈ downSet F G L b x := by
  have hn : i ∉ upSet F b := fun hp => pos.ne' (h.up_steady hp _ hj)
  have ha := F.sub _ (F.roots hi) hj
  refine mem_downSet.mpr ⟨hi,hn,(h.drop _ ha pos).trans ?_⟩
  rw [←h.from_positive ha pos]
  exact traffic.mono (Tree.descend (F.roots hi) hj) Subset.rfl

theorem quiet (hi : i ∈ F.R) (hn : i ∉ downSet F G L b x) : steady F r i := by
  intro j hj
  exact ((h.dec _ (F.sub _ (F.roots hi) hj)).eq_or_lt.resolve_right
    (fun hp => hn (h.down_of_drop hi hj hp))).symm

theorem old_edge (he : e ∈ outsideSet F G) (hx : 0 < x e) (a : G.toEnds.joins u e v)
    (hu : F.top u ∉ upSet F b) (hv : F.top v ∉ upSet F b) : e ∈ R := by
  have ht := outside_sub _ _ he
  obtain ⟨ha,hb⟩ := a.both (h.ends ht)
  apply (h.exactR _ ht).mp
  apply le_antisymm (h.dual.feasible _ ht)
  exact sub_nonpos.mp ((h.tight_sum he (h.active _ he hx) a).symm.trans_le
    (add_nonpos (h.low ha hu) (h.low hb hv)))

end Change
end
end GM
