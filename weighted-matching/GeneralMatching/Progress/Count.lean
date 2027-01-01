import GeneralMatching.Progress.Billing

/-!
補題 6 の未被覆数評価。良い成分に属さない点を余らせた個数も一緒に抑える。
-/
namespace GM
open Finset Move
noncomputable section

open scoped Classical in
def hit (F : Tree) (G : Network) (L : ℕ) (x : ℕ → ℕ)
    (y b r : ℕ → Money) (H : Nodes) :=
  (still F G L b x).filter fun i => ∃ j ∈ exposed F y b r i, j ∉ H

variable {F : Tree} {G : Network} {K : Cycles} {R H A B S V U : Nodes}
  {L : ℕ} {x w f : ℕ → ℕ} {c y b r : ℕ → Money} {i j e : ℕ} {ν : Nodes → ℤ}

@[simp] theorem mem_hit : i ∈ hit F G L x y b r H ↔
    i ∈ still F G L b x ∧ ∃ j ∈ exposed F y b r i, j ∉ H := by classical exact mem_filter

theorem hit_sub (F : Tree) (G : Network) (L : ℕ) (x : ℕ → ℕ)
    (y b r : ℕ → Money) (H : Nodes) : hit F G L x y b r H ⊆ still F G L b x :=
  fun _ hi => (mem_hit.mp hi).1

namespace Change
variable (h : Change F G K R c y L w b r x)
  (bar : Barrier (nextGraph F G y b r) (nextEdges F G c y b r) H ν)
include h bar

theorem old_count (sub : R ⊆ G.E) (un : U ⊆ F.R) (old : Paired (upper F G.toEnds) R (F.R\U)) :
    ν ((still F G L b x).biUnion (exposed F y b r)) +
      (U ∩ (downSet F G L b x ∪ hit F G L x y b r H)).card + (upSet F b).card ≤
      (U.card:ℤ) + (downSet F G L b x).card := by
  refine bar.bill_three (D:=exposed F y b r) (Z:=still F G L b x)
    (up_sub ..) (down_sub ..) (class_dis ..) rfl un (hit_sub ..) old
    h.keep.roots.sep (fun _ hi _ hj => h.press sub hi hj) ?_ ?_ (fun _ hi _ hj => h.still_pair sub bar hi hj)
  · intro i hi
    obtain ⟨hr,_,hq⟩ := mem_still.mp hi
    obtain ⟨v,hv⟩ := h.expose_nonempty (F.roots hr) (.inl hr)
    exact (bar.free hv (bar.matched (h.expose_pairs (F.roots hr) (h.quiet hr hq).frozen hv))).trans
      (bar.point v)
  · intro i hi
    obtain ⟨hi,v,hv,hb⟩ := mem_hit.mp hi
    obtain ⟨hr,_,hq⟩ := mem_still.mp hi
    exact (bar.free hv (bar.matched (h.expose_pairs (F.roots hr) (h.quiet hr hq).frozen hv))).trans
      (bar.bad v hb)

omit bar in
theorem unroll (sub : A ⊆ upSet F b) : A.biUnion (exposed F y b r) = A := by
  have part : Parts A A (exposed F y b r) :=
    (Parts.singleton _).congr (fun i hi => h.keep.stays (h.up_front (sub hi)))
  exact part.cover

theorem pieces (a : A ⊆ upSet F b) :
    ν (F.frontier (newcomers F y b r)) ≤
      ν ((still F G L b x).biUnion (exposed F y b r)) +
      (ν (((downSet F G L b x).biUnion (exposed F y b r)) ∪ A) + ν (upSet F b \ A)) := by
  let D := exposed F y b r
  let P := upSet F b
  let Q := downSet F G L b x
  let Z := still F G L b x
  have sub : P ∪ Q ⊆ F.R := union_subset (up_sub ..) (down_sub ..)
  have eq : F.R = Z ∪ (Q ∪ A ∪ (P\A)) := by
    rw [union_assoc Q,union_sdiff_of_subset a,union_comm Q]
    exact (sdiff_union_of_subset sub).symm
  have ds : Disjoint (Q ∪ A) (P\A) := disjoint_union_left.mpr
    ⟨Disjoint.mono_right sdiff_subset (class_dis ..).symm,disjoint_sdiff⟩
  have dt : Disjoint Z (Q ∪ A ∪ (P\A)) := by
    rw [union_assoc Q,union_sdiff_of_subset a,union_comm Q]
    exact disjoint_sdiff.symm
  have roots : Parts (F.frontier (newcomers F y b r)) F.R D := h.keep.roots
  have d1 := join_disjoint roots.sep (eq.symm ▸ subset_union_left) (eq.symm ▸ subset_union_right) dt
  have d2 := join_disjoint roots.sep (union_subset (down_sub ..) (a.trans (up_sub ..)))
    (sdiff_subset.trans (up_sub ..)) ds
  have t := bar.split _ _ d1
  have u := bar.split _ _ d2
  rw [←join_union,←eq,roots.cover] at t
  apply t.trans
  apply add_le_add le_rfl
  rw [join_union]
  rw [join_union,show A.biUnion D = _ from h.unroll a,
    show (P\A).biUnion D = _ from h.unroll sdiff_subset] at u ⊢
  exact u

omit h in
theorem spare_count (A : Nodes) : ν A + (A \ H).card ≤ (A.card:ℤ) := by
  have le := bar.sum (Parts.singleton A)
  have h' := Finset.sum_le_sum (s:=A) fun i _ =>
    show ν {i} ≤ unit H i from by
      unfold unit
      split
      · exact bar.point i
      · exact bar.bad _ ‹_›
  rw [unit_sum_eq] at h'
  have := card_sdiff_add_card_inter A H
  omega

theorem count (sub : R ⊆ G.E) (un : U ⊆ F.R) (old : Paired (upper F G.toEnds) R (F.R\U))
    (a : Assign (targets F G L b r x) (upSet F b) (connect F G c y b r) f) :
    ν (F.frontier (newcomers F y b r)) +
      (U ∩ (downSet F G L b x ∪ hit F G L x y b r H)).card +
      (vacant (targets F G L b r x) (upSet F b) f ∩ (upSet F b \ H)).card ≤ (U.card:ℤ) := by
  have v := h.old_count bar sub un old
  have w := h.pieces bar a.image_sub
  have q := h.fill bar a
  have s := spare_count bar (vacant (targets F G L b r x) (upSet F b) f)
  have eq : vacant (targets F G L b r x) (upSet F b) f ∩ (upSet F b \ H) =
      vacant (targets F G L b r x) (upSet F b) f \ H := by
    ext i; simp only [mem_inter,mem_vacant,mem_sdiff]; tauto
  rw [eq]
  have := a.num
  unfold vacant at *
  omega

end Change
end
end GM
