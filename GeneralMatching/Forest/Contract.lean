import GeneralMatching.Forest.Interpolation

/-!
一時縮約。旧指定辺上の補間は、追加した節点の係数を零にしても可能。
-/
namespace GM
open Finset
noncomputable section

structure Contract {F : Tree} (G : Network) (K : Cycles) (T : Nodes) (P : F.Fold)
    (H : Cycles) : Prop where
  old : ∀ i ∈ F.I, H i = K i
  new : ∀ i ∈ P.fresh, Ring (upper F G.toEnds).joins (P.block i) (H i)
  sub : ∀ i ∈ P.fresh, support H i ⊆ T

structure Prepared (F : Tree) (G : Network) (K : Cycles) (R A : Nodes) : Prop
    extends Design F G K where
  recorded : links F K ⊆ R
  validR : R ⊆ G.E
  old : A ⊆ F.branch
  free : ∀ w : ℕ → ℝ, ∃ p : ℕ → ℝ, (∀ e ∈ R, charge F G.toEnds p e = w e) ∧
    ∀ i ∈ F.branch, i ∉ A → p i = 0

variable {F : Tree} {G : Network} {K H : Cycles} {S T U : Nodes} {P : F.Fold} {i j v e : ℕ}

theorem Tree.Fold.charge {A : Type} [AddCommMonoid A] (P : F.Fold) (g : Ends) (p : ℕ → A)
    (e : ℕ) : GM.charge P.grow g (slice F.I p) e = GM.charge F g p e := by
  unfold GM.charge
  apply Eq.trans (sum_subset P.subset (f:=fun i =>
    if Crosses g (P.grow.D i) e then slice F.I p i else 0) (by
      intro a _ ha; simp [slice,ha])).symm
  exact sum_congr rfl fun i hi => by rw [show P.grow.D i = _ from P.downeq hi,slice,if_pos hi]

namespace Contract

theorem cycle (h : Contract G K T P H) (d : Design F G K) (sub : T ⊆ G.E)
    (hi : i ∈ P.grow.branch) : Ring (joinsBelow P.grow G.toEnds) (P.grow.C i) (H i) := by
  rw [P.branch] at hi
  rcases mem_union.mp hi with hi|hi
  · have ht := F.branch_sub hi
    rw [show P.grow.C i = _ from P.child_eq ht,h.old _ ht]
    apply (d.cycle _ hi).change
    intro a ha e _ b hb he
    unfold joinsBelow
    rw [show P.grow.D a = _ from P.downeq (F.kids _ ht ha),
      show P.grow.D b = _ from P.downeq (F.kids _ ht hb)]
    exact he
  · obtain ⟨hb,hn⟩ := mem_sdiff.mp hi
    rw [show P.grow.C i = P.block i from if_neg hn]
    apply (h.new _ hi).change
    intro a ha e he b hc hu
    obtain ⟨hx,hy⟩ := d.ends (sub (h.sub _ hi (mem_support.mpr he)))
    unfold joinsBelow
    rw [show P.grow.D a = _ from P.downeq (F.roots (P.parts.sub hb ha)),
      show P.grow.D b = _ from P.downeq (F.roots (P.parts.sub hb hc))]
    exact Tree.below_of_upper hx hy hu

theorem uses (h : Contract G K T P H) : links P.grow H ⊆ used F K T := by
  intro e he
  obtain ⟨i,hi,he⟩ := mem_links.mp he
  rw [P.branch] at hi
  rcases mem_union.mp hi with hk|hk
  · rw [mem_support,h.old _ (F.branch_sub hk)] at he
    exact mem_used.mpr (.inr (mem_links.mpr ⟨i,hk,mem_support.mpr he⟩))
  · exact mem_used.mpr (.inl (h.sub _ hk he))

theorem design (h : Contract G K T P H) (d : Design F G K) (sub : T ⊆ G.E) :
    Design P.grow G H :=
  ⟨P.leaves.trans d.leaves,fun i hi => by
    rw [P.leaves] at hi; rw [h.old _ (F.leaves_sub hi),d.empty _ hi],
    fun _ hi => h.cycle d sub hi,h.uses.trans (union_subset sub d.valid)⟩

theorem prepare (h : Contract G K T P H) (d : Frame F G K T) :
    Prepared P.grow G H (used F K T) F.branch where
  toDesign := h.design d.toDesign d.sub
  recorded := h.uses
  validR := d.valid_used
  old := by rw [P.branch]; exact subset_union_left
  free := by
    intro w
    obtain ⟨p,hp⟩ := d.interpolate w
    refine ⟨slice F.I p,fun e he => (P.charge _ _ _).trans (hp e he),?_⟩
    intro i hi hn
    rw [P.branch] at hi
    exact if_neg (mem_sdiff.mp ((mem_union.mp hi).resolve_left hn)).2

end Contract

namespace Tree.Keep

theorem charge_parts {A : Type} [AddCommMonoid A] (h : Keep F U) (g : Ends)
    (p : ℕ → A) (e : ℕ) :
    charge h.prune g p e + (∑ i ∈ F.I \ U, if Crosses g (F.D i) e then p i else 0) =
    charge F g p e :=
  (add_comm ..).trans (sum_sdiff h.small)

theorem charge_eq {A : Type} [AddCommMonoid A] (h : Keep F U) (g : Ends) (p : ℕ → A)
    (hz : ∀ i ∈ F.I, i ∉ U → p i = 0) (e : ℕ) : charge h.prune g p e = charge F g p e := by
  rw [←h.charge_parts]
  have z (i) (hi : i ∈ F.I \ U) : (if Crosses g (F.D i) e then p i else 0) = 0 := by
    rw [hz _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]; simp
  rw [sum_eq_zero z,add_zero]

theorem external (h : Keep F U) {g : Ends} (ha : g.a e ∈ U) (hb : g.b e ∈ U)
    (he : External F g e) : External h.prune g e :=
  fun eq => he ((h.top ha).symm.trans ((congrArg F.top eq).trans (h.top hb)))

theorem branch_removed (h : Keep F U) (hi : i ∈ F.I) (hn : i ∉ U) : i ∈ F.branch :=
  mem_branch.mpr ⟨hi,fun hl => hn (h.tips hl)⟩

end Tree.Keep
end
end GM
