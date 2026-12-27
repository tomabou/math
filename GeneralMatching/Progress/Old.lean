import GeneralMatching.Progress.Pressure

/-! 旧記録の外辺が P に接すれば反対側は Q である。 -/
namespace GM
open Finset Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R : Nodes} {L : ℕ} {x : ℕ → ℕ}
  {c y b r : ℕ → Money} {i j a d e u v : ℕ} {g : Ends}

theorem joinsBelow.ends (h : joinsBelow F g i e j) :
    ∃ u ∈ F.D i, ∃ v ∈ F.D j, g.joins u e v :=
  h.elim (fun t => ⟨_,t.1,_,t.2,Or.inl ⟨rfl,rfl⟩⟩)
    (fun t => ⟨_,t.1,_,t.2,Or.inr ⟨rfl,rfl⟩⟩)

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem old_link (sub : R ⊆ G.E) (r : (upper F G.toEnds).adj R i j) (ne : i ≠ j) :
    ∃ e ∈ outsideSet F G, e ∈ R ∧ ∃ u ∈ F.D i, ∃ v ∈ F.D j, G.toEnds.joins u e v := by
  obtain ⟨e,he,t⟩ := r
  have bd := h.ends (sub he)
  exact ⟨e,mem_outside.mpr ⟨sub he,t.ne ne⟩,he,(Tree.below_of_upper bd.1 bd.2 t).ends⟩

theorem press (sub : R ⊆ G.E) (hi : i ∈ upSet F b) (hj : j ∈ F.R) (ne : i ≠ j)
    (adj : (upper F G.toEnds).adj R i j) : j ∈ downSet F G L b x := by
  obtain ⟨e,he,hr,u,hu,v,hv,a⟩ := h.old_link sub adj ne
  by_contra hn
  have t := h.limit _ he
  have ht := (h.exactR e (sub hr)).mpr hr
  rw [a.eval,(h.up_steady hi).delta (mem_upSet.mp hi).1 hu,(h.quiet hj hn).delta hj hv,slack,ht,
    sub_self] at t
  exact t.not_gt (add_pos_of_pos_of_nonneg (mem_upSet.mp hi).2 (h.inc _ hj))

theorem same_edge (he : e ∈ outsideSet F G) (hr : e ∈ R) (a : G.toEnds.joins u e v)
    (xu : delta F b r u = 0) (xv : delta F b r v = 0) : e ∈ nextEdges F G c y b r := by
  obtain ⟨ha,hb⟩ := mem_outside.mp he
  obtain ⟨hu,hv⟩ := (h.restrict h.keep).ends ha
  obtain ⟨hu',hv'⟩ := h.ends ha
  refine (mem_record h.keep).mpr ⟨ha,h.keep.external hu hv hb,?_⟩
  rw [Tight,updated_sum,outside_delta hu' hv' hb,a.eval,xu,xv,add_zero,add_zero]
  exact (h.exactR e ha).mpr hr

theorem over_edge (he : e ∈ G.E) (a : G.toEnds.joins u e v) :
    (newTop F (newcomers F y b r) u ∈ exposed F y b r (F.top u) ∧
     newTop F (newcomers F y b r) v ∈ exposed F y b r (F.top v)) := by
  have p (w) (hw : w ∈ h.keep.prune.I) :
      newTop F (newcomers F y b r) w ∈ exposed F y b r (F.top w) :=
    Tree.mem_exposed.mpr ⟨by
      change h.keep.prune.top w ∈ F.D (F.top w)
      rw [←h.keep.top hw]; exact Tree.located (h.keep.small (h.keep.prune.roots (Tree.index hw))),
      Tree.index hw⟩
  obtain ⟨hu,hv⟩ := a.both ((h.restrict h.keep).ends he)
  exact ⟨p _ hu,p _ hv⟩

theorem unchanged (hi : i ∈ F.R) (np : i ∉ upSet F b) (nq : i ∉ downSet F G L b x)
    (hu : u ∈ F.D i) : delta F b r u = 0 := ((h.quiet hi nq).delta hi hu b).trans (h.no_rise hi np)

end Change
end
end GM
