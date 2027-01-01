import GeneralMatching.Update.Keep

/-! 森を開いた後の記録と指定閉路。成功時の実数価格、失敗解析用の観測証明。 -/
namespace GM
open Finset Move
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {R A T U : Nodes}
  {c y b r : ℕ → Money} {L n : ℕ} {w x : ℕ → ℕ} {i j e : ℕ}

theorem Tree.Keep.pruned_dual (h : F.Keep U) (d : Dual F G c y)
    (z : ∀ i ∈ F.I, i ∉ U → y i = 0) :
    Dual h.prune G c y := by
  refine ⟨h.prune_leaves.trans d.vertices,h.odd d.odd,?_,?_⟩
  · intro i hi; rw [h.prune_branch] at hi; exact d.sign _ (mem_inter.mp hi).2
  · intro e he; rw [h.charge_eq _ _ z]; exact d.feasible e he

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem initial (he : e ∈ links F K) : Tight F G.toEnds c y e :=
  (h.exactR _ (h.valid he)).mpr (h.recorded he)

theorem retained (he : e ∈ links h.keep.prune K) : e ∈ links F K ∧
    Tight F G.toEnds c (updated F y b r) e := by
  obtain ⟨i,hi,hm⟩ := mem_links.mp he
  rw [Tree.Keep.prune_branch] at hi
  obtain ⟨hu,hb⟩ := mem_inter.mp hi
  have old : e ∈ links F K := mem_links.mpr ⟨i,hb,hm⟩
  refine ⟨old,Eq.trans ?_ (h.initial old)⟩
  refine sum_congr rfl (fun j hj => ?_)
  split
  · next hc =>
    obtain ⟨ha,ne⟩ := Tree.crosses_below (F.branch_sub hb) (h.between hb hm) hj hc
    exact below_eq (F.branch_sub hb) (h.below hu) ha ne
  · rfl

theorem final_dual : Dual h.keep.prune G c (updated F y b r) :=
  h.keep.pruned_dual h.after fun _ hi => h.gone hi

theorem final_tight (he : e ∈ used h.keep.prune K (observe F G c (updated F y b r)).2) :
    Tight h.keep.prune G.toEnds c (updated F y b r) e := by
  rw [Tight,h.keep.charge_eq _ _ (fun _ hi => h.gone hi)]
  rcases mem_used.mp he with he|he
  · exact ((mem_record h.keep).mp he).2.2
  · exact (h.retained he).2

theorem before (he : e ∈ G.E) (inner : ¬External F G.toEnds e)
    (tight : Tight F G.toEnds c (updated F y b r) e) : e ∈ R := by
  obtain ⟨ha,hb⟩ := h.ends he
  rw [Tight,updated_sum,inside_delta inner _ _ ha hb,←sub_eq_add_neg] at tight
  exact (h.exactR e he).mp (le_antisymm (h.dual.feasible e he)
    (tight.ge.trans (sub_le_self _ (charge_pos _ h.dec _))))

theorem active_record (he : e ∈ outsideSet F G) (pos : 0 < x e) :
    e ∈ (observe F G c (updated F y b r)).2 := by
  obtain ⟨ha,hb⟩ := mem_outside.mp he
  obtain ⟨hu,hv⟩ := (h.restrict h.keep).ends ha
  exact (mem_record h.keep).mpr ⟨ha,h.keep.external hu hv hb,h.active _ he pos⟩

omit h in
theorem snapshot {p z : ℕ → ℝ} (h : Change F G K R (dyedCost F G R A n z) (tint A p z)
    L w b r x) :
    let obs := observe F G (dyedCost F G R A n z) (updated F (tint A p z) b r)
    Snapshot F G K R A n z obs.1 obs.2 := by
  let a := adjust F b r
  refine ⟨h.keep,fun _ he => ((mem_record h.keep).mp he).1,
    fun _ he => ((mem_record h.keep).mp he).2.1,fun i => secondPrice (a i),?_,?_,?_⟩
  · intro e he
    have t := ((mem_record h.keep).mp he).2.2
    rw [Tight,updated_sum,add_comm,←eq_sub_iff_add_eq] at t
    rw [←price_charge,show charge F G.toEnds a e = _ from t]
    exact congrArg secondPrice (dyed_slack F G R A p z n e)
  · intro e he
    obtain ⟨hm,ht⟩ := h.retained he
    have hb := h.initial hm
    rw [Tight,updated_sum,hb,add_eq_left] at ht
    rw [←price_charge,show charge F G.toEnds a e = 0 from ht,map_zero]
  · intro i hi hn
    have eq : a i = -tint A p z i := eq_neg_of_add_eq_zero_left
      ((add_comm ..).trans (h.gone hi hn))
    dsimp only
    rw [eq,map_neg]; rfl

end Change
end
end GM
