import GeneralMatching.Progress.Old

/-!
開いた節点の子のうち、減少のない枝は丸ごと新しい根になる。
そのような子を結ぶ指定辺は、親やその祖先の価格の変化に影響されない。
-/
namespace GM
open Finset Move
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {R H : Nodes} {L : ℕ} {x : ℕ → ℕ}
  {c y b r : ℕ → Money} {i j a d e u v : ℕ} {g : Ends} {ν : Nodes → ℤ}

theorem steady.path (hi : i ∈ F.I) (hs : steady F r i) (hu : u ∈ F.D i) :
    F.height r u = F.height r i := by
  refine Tree.path_induction (P:=fun a => F.height r a = F.height r i) hi rfl ?_ _ hu
  intro a ha ih k hk
  have aa := F.sub _ hi ha
  rw [Tree.height_child _ aa hk,ih,hs _ (Tree.descend hi ha (Tree.child_in aa hk)),add_zero]

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem kept_child (hi : i ∈ F.I) (hj : j ∈ F.C i) (z : r j = 0) :
    j ∈ newcomers F y b r := by
  have aa := F.kids _ hi hj
  refine mem_kept.mpr ⟨aa,or_iff_not_imp_left.mpr (fun hn => ?_)⟩
  have nr := Tree.nonroot hi hj
  rw [updated,adjust,slice,if_neg nr,z,sub_self,add_zero]
  exact h.inner _ (Tree.mem_branch.mpr ⟨aa,hn⟩) nr

theorem front_child (hi : i ∈ F.I) (hn : i ∉ newcomers F y b r) (hj : j ∈ F.C i) (z : r j = 0) :
    j ∈ F.frontier (newcomers F y b r) :=
  Tree.mem_frontier.mpr ⟨h.kept_child hi hj z,.inr (by rw [Tree.parent_eq hi hj]; exact hn)⟩

theorem natural (hi : i ∈ F.I) (hn : i ∉ newcomers F y b r) (hj : j ∈ F.C i) (z : r j = 0) :
    exposed F y b r j = {j} := h.keep.stays (h.front_child hi hn hj z)

theorem children (hi : i ∈ F.I) (hn : i ∉ newcomers F y b r) (fr : Frozen F r i) :
    exposed F y b r i = F.C i := by
  have eq := h.keep.children hi hn
  have q : Parts (exposed F y b r i) (F.C i) (fun j => {j}) := eq.congr fun j hj =>
    (h.natural hi hn hj (fr _ (Tree.child_in hi hj) (Tree.child_ne hi hj))).symm
  exact q.cover.symm.trans (Parts.singleton (F.C i)).cover

theorem new_branch (hi : i ∈ F.I) (hn : i ∉ newcomers F y b r) (ha : a ∈ F.C i)
    (hb : d ∈ F.C i) (sa : steady F r a) (sb : steady F r d) (hs : e ∈ support K i)
    (edge : (F.lower i G.toEnds).joins a e d) :
    e ∈ nextEdges F G c y b r ∧ (nextGraph F G y b r).joins a e d := by
  have branch := h.keep.branch_removed hi hn
  have usee : e ∈ links F K := mem_links.mpr ⟨i,branch,hs⟩
  have t := h.between branch hs
  obtain ⟨_,_,hu,hv,out⟩ := Tree.lower_edge hi t
  have ne := edge.out out
  have via : joinsBelow F G.toEnds a e d := by
    change (F.child i (G.a e) = a ∧ F.child i (G.b e) = d) ∨
      (F.child i (G.b e) = a ∧ F.child i (G.a e) = d) at edge
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hv,hu⟩
  have memA := F.kids _ hi ha
  have memB := F.kids _ hi hb
  have fa := h.front_child hi hn ha (sa _ (F.self _ memA))
  have fb := h.front_child hi hn hb (sb _ (F.self _ memB))
  have new := Tree.upper_joins (F:=h.keep.prune) fa fb via
  refine ⟨(mem_record h.keep).mpr ⟨h.valid usee,new.ne ne,?_⟩,new⟩
  obtain ⟨u,h1,v,h2,ad⟩ := via.ends
  have z := Tree.internal_edge r hi t
  rw [ad.eval,sa.path memA h1,sb.path memB h2,Tree.height_child r hi ha,Tree.height_child r hi hb,
    sa _ (F.self _ memA),sb _ (F.self _ memB),add_zero] at z
  have zero : charge F G.toEnds r e = 0 := (add_eq_right.mp z.symm)
  obtain ⟨x1,x2⟩ := h.ends (h.valid usee)
  rw [Tight,updated_sum,inside_delta (h.internal usee) _ _ x1 x2,zero,neg_zero,add_zero]
  exact h.initial usee

theorem near (hi : i ∈ F.I) (hn : i ∉ newcomers F y b r) (ha : a ∈ F.C i)
    (hb : d ∈ F.C i) (sa : steady F r a) (sb : steady F r d)
    (adj : (F.lower i G.toEnds).adj (support K i) a d) :
    (nextGraph F G y b r).adj (nextEdges F G c y b r) a d := by
  obtain ⟨e,he,edge⟩ := adj
  exact ⟨e,h.new_branch hi hn ha hb sa sb he edge⟩

end Change
end
end GM
