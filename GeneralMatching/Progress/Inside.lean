import GeneralMatching.Progress.Expand

/-! 補題 6「内部を埋める」。指定数の合計から一を引いた上界を部分木で帰納する。 -/
namespace GM
open Finset Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R H A B S V U : Nodes}
  {L : ℕ} {x w f : ℕ → ℕ} {c y b r : ℕ → Money} {i j e : ℕ}
  {D C : ℕ → Nodes} {ν : Nodes → ℤ} {g : Ends}

theorem Parts.separate (p : Parts V S D) (sub : A ⊆ S) :
    V = A.biUnion D ∪ (S\A).biUnion D ∧ Disjoint (A.biUnion D) ((S\A).biUnion D) :=
  ⟨by rw [←join_union,union_sdiff_of_subset sub,p.cover],
    join_disjoint p.sep sub sdiff_subset disjoint_sdiff⟩

theorem Barrier.accumulate (h : Barrier g R H ν) (part : Parts V S D)
    (m : Parts B S C) (sub : A ⊆ S)
    (child : ∀ j ∈ A, ν (D j) + 1 ≤ (C j).card)
    (rest : ν ((S\A).biUnion D) + 1 ≤ A.card) :
    ν V + 1 ≤ B.card := by
  have bound := Finset.sum_le_sum child
  rw [Finset.sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at bound
  have le := card_le_card (m.bi_sub sub)
  rw [(m.of_subset sub).card] at le
  have e : ∑ i ∈ A, ((C i).card:ℤ) ≤ B.card := by exact_mod_cast le
  obtain ⟨eq,ds⟩ := part.separate sub
  have p := h.split _ _ ds
  rw [←eq] at p
  have a := h.sum (part.of_subset sub)
  omega

namespace Change
variable (h : Change F G K R c y L w b r x)
  (bar : Barrier (nextGraph F G y b r) (nextEdges F G c y b r) H ν)
  (asgn : Assign (targets F G L b r x) (upSet F b) (connect F G c y b r) f)
include h bar asgn

theorem fill_one (hi : i ∈ targets F G L b r x) :
    ν (expand F y b r (targets F G L b r x) f i) ≤ 0 := by
  obtain ⟨v,hv,adj⟩ := asgn.edge i hi
  have ha := (mem_targets.mp hi).1
  have hm := bar.matched (h.expose_pairs ha (target_frozen hi) hv)
  have ne : f i ∉ exposed F y b r i := fun he =>
    disjoint_left.mp (no_up ha (mem_downSet.mp (h.target_top hi)).2.1)
      (Tree.mem_exposed.mp he).1 (asgn.maps _ hi)
  rw [expand,target_single hi,image_singleton,union_comm,singleton_union]
  exact bar.attach hv hm ne adj

theorem fill_inside (hi : i ∈ F.I) (hQ : F.top i ∈ downSet F G L b x)
    (ne : (under F (targets F G L b r x) i).Nonempty) :
    ν (expand F y b r (targets F G L b r x) f i) + 1 ≤ (under F (targets F G L b r x) i).card := by
  let J := targets F G L b r x
  let D := expand F y b r J f
  refine F.down_induction (P:=fun i => F.top i ∈ downSet F G L b x →
    (under F J i).Nonempty → ν (D i) + 1 ≤ (under F J i).card) ?_ i hi hQ ne
  intro a ha ih hq he
  by_cases ht : a ∈ J
  · have one : ν (D a) ≤ 0 := h.fill_one bar asgn ht
    rw [target_single ht,card_singleton]; omega
  obtain ⟨u,hu⟩ := he
  obtain ⟨hd,hj⟩ := mem_under.mp hu
  have gone := h.target_opens ha hj hd (fun eq => ht (eq ▸ hj))
  let A := (F.C a).filter fun j => (under F J j).Nonempty
  have sub : A ⊆ F.C a := filter_subset _ _
  have part := under_children ha ht
  obtain ⟨k,hk,hm⟩ := part.mem.mp hu
  have act : k ∈ A := mem_filter.mpr ⟨hk,_,hm⟩
  apply bar.accumulate (h.expanded_kids asgn ha hq ht gone) part sub
  · intro j hj
    obtain ⟨hc,hs⟩ := mem_filter.mp hj
    exact ih j hc (by rw [Tree.same ha (Tree.child_in ha hc)]; exact hq) hs
  have emp (j) (hj : j ∈ F.C a \ A) : under F J j = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun e =>
      (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,e⟩))
  have quiet (j) (hj : j ∈ F.C a \ A) :=
    h.unselected (F.kids _ ha (mem_sdiff.mp hj).1) (emp _ hj)
  have eq : (F.C a \ A).biUnion D = F.C a \ A := by
    refine (biUnion_congr rfl (t₂:=fun j => {j}) ?_).trans (Parts.singleton _).cover
    intro j hj
    have hc := (mem_sdiff.mp hj).1
    have e := h.natural ha gone hc (quiet _ hj _ (F.self _ (F.kids _ ha hc)))
    simp only [D,expand,emp _ hj,image_empty,union_empty,e]
  rw [eq]
  obtain ⟨p,kp⟩ := (h.toDesign.lower (h.keep.branch_removed ha gone)).pairs hk
  apply bar.remove sub act (k:=F.lower a G.toEnds) (E:=support K a)
    ⟨_,p,fun _ he => mem_support.mpr (kp he)⟩
  intro i hi j hj ne edge
  exact bar.pair _ _ ne (h.near ha gone (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
    (quiet _ hi) (quiet _ hj) edge)

theorem fill :
    ν (((downSet F G L b x).biUnion (exposed F y b r)) ∪ (targets F G L b r x).image f) +
      (downSet F G L b x).card ≤ (targets F G L b r x).card := by
  have h1 := bar.sum (h.expanded_roots asgn)
  have h2 := sum_le_sum (s:=downSet F G L b x) fun i hi =>
    h.fill_inside bar asgn (F.roots (mem_downSet.mp hi).1)
      (by rw [Tree.own (mem_downSet.mp hi).1]; exact hi) (h.cover_down hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←Nat.cast_sum,←h.all_targets.card] at h2
  exact (add_le_add h1 le_rfl).trans h2

end Change
end
end GM
