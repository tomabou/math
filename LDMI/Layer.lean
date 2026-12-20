import LDMI.Reserve

/-! How a local layer changes under wrapping and expansion. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {J U : Finset V} {u : V → Menu V} {b k h i j x g : V}
set_option linter.unusedSectionVars false

structure Insert (I : Problem V K W) (r : State V K W) (z : Site V) (U : Finset V)
    (b x g : V) : Prop extends Wrap I r (z.sky r) U b x g where
  opened : z.Open r

namespace Insert
variable (w : Insert I r z U b x g)
include w
local notation "s" => r.wrap I.f (z.sky r) U b x g
local notation "t" => I.f.mate b

theorem focus : Focus I r z := ⟨w.old,w.opened⟩
theorem result : Focus I s z := by
  refine ⟨w.ordinary,?_⟩
  cases z
  · trivial
  exact w.more w.opened

theorem sub : U ⊆ z.core r I.f := by
  cases z with
  | all => exact w.seat.sub
  | inner k =>
    have ak : k ∈ r.d.cuts := w.opened
    have hk : k ∈ (Site.inner k).sky r := mem_filter.mpr ⟨ak,r.d.center _⟩
    have ht : U ⊆ (Site.inner k).room r I.f := w.seat.under k hk
    rw [w.focus.decomp,Site.roots_inner] at ht
    have := w.seat.tip k hk
    grind

theorem roots : z.roots s I.f = z.roots r I.f := by cases z <;> rfl
theorem real : z.real s I.f = z.real r I.f := by
  cases z
  · rfl
  exact w.reals w.opened

theorem labels : z.labels s = insert b (z.labels r) := by
  cases z with
  | all => rfl
  | inner k =>
    have hk : k ∈ r.d.cuts := w.opened
    have ksky : k ∈ (Site.inner k).sky r := mem_filter.mpr ⟨hk,r.d.center _⟩
    have nt : t ∉ r.d.cuts := fun e => w.free.2 (w.old.bud_live e)
    simp only [Site.labels_inner,Dual.below,w.under ksky,w.cuts]
    grind

theorem outside : (s).d.cuts \ z.labels s = r.d.cuts \ z.labels r := by
  rw [w.cuts,w.labels]; have := w.fresh; grind

theorem space (sp : Space I r z) : Space I s z := by
  unfold Space; rw [w.outside,w.real]; exact sp

theorem still (hk : k ∈ z.labels r) : Keeps I.f r s k :=
  w.keeps (z.label_sub _ hk) (w.focus.no_sky hk)

theorem top : z.top s = insert b (z.top r \ U) := by
  ext i
  rw [Site.mem_top,w.labels,mem_insert,mem_insert,mem_sdiff,Site.mem_top]
  by_cases ib : i = b
  · subst i
    apply iff_of_true _ (.inl rfl)
    refine ⟨.inl rfl,?_⟩
    intro h hh
    rcases mem_insert.mp hh with eq|hh
    · subst h; exact w.lam.out b w.cut
    exact (w.bud_iff (z.label_sub _ hh)).not.mpr (w.focus.no_sky hh)
  by_cases hi : i ∈ z.labels r
  · have e : i ∈ (s).d.inside b ↔ i ∈ U := w.iff_in (w.old.bud_live (z.label_sub _ hi))
    have eq : ∀ k ∈ z.labels r, (s).d.inside k = r.d.inside k := fun _ hk => (w.still hk).inside
    constructor
    · intro m
      exact Or.inr ⟨⟨hi,fun k hk => by rw [← eq _ hk]; exact m.2 _ (mem_insert_of_mem hk)⟩,
        e.not.mp (m.2 _ (mem_insert_self ..))⟩
    · intro m
      obtain ⟨⟨_,hn⟩,n⟩ := m.resolve_left ib
      refine ⟨Or.inr hi,?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact e.not.mpr n
      rw [eq _ hk]; exact hn k hk
  · grind

theorem maximal : b ∈ z.top s := by rw [w.top]; exact mem_insert_self ..

theorem rich_of (e : ∀ k ∈ r.d.cuts, k ∈ U → ∃ i ∈ I.f.real ∩ U, i ∉ r.d.inside k) :
    Rich I.f (s).d b := by
  unfold Rich
  rw [w.below]
  intro k hk
  obtain ⟨m,n⟩ := mem_inter.mp hk
  obtain ⟨i,hi,ni⟩ := e k m n
  obtain ⟨ri,ui⟩ := mem_inter.mp hi
  refine ⟨i,Dual.mem_reals.mpr ⟨ri,(w.iff_in (w.part_live ui)).mpr ui⟩,?_⟩
  exact (w.iff_old m (w.part_live ui)).not.mpr ni

theorem group_rich (e : U = J.biUnion r.d.bag) (j : J ⊆ z.top r) (m : 1 < J.card) :
    Rich I.f (s).d b := by
  apply w.rich_of
  intro k hk kn
  rw [e] at kn ⊢
  obtain ⟨h,hh,v⟩ := mem_biUnion.mp kn
  have ex : ∃ y ∈ J, h ≠ y := by
    by_contra! hn
    exact m.not_ge (card_le_one.mpr (fun i hi l hl => (hn _ hi).symm.trans (hn _ hl)))
  obtain ⟨y,hy,dy⟩ := ex
  obtain ⟨i,hi⟩ := w.old.lam.hit _ (z.top_cut _ (j hy))
  have u := r.d.under y (Dual.mem_reals.mp hi).2
  refine ⟨i,mem_inter.mpr ⟨(Dual.mem_reals.mp hi).1,mem_biUnion.mpr ⟨y,hy,u⟩⟩,?_⟩
  have ds := w.focus.top_disj (j hh) (j hy) dy
  intro ge
  apply disjoint_left.mp ds _ u
  rcases Dual.mem_bag.mp v with eq|v
  · subst k; exact r.d.under h ge
  exact r.d.under h (w.old.lam.trans (z.top_cut _ (j hh)) hk v ge)

theorem equip (eq : Equipped I.f r u (z.labels r)) {q : Menu V}
    (hq : Ready I.f (s).d (s).A ((s).live I.f) b q) :
    Equipped I.f s (Function.update u b q) (z.labels s) := by
  rw [w.labels]
  intro h hh
  rcases mem_insert.mp hh with e|hh
  · subst h; rw [Function.update_self]; exact hq
  rw [Function.update_of_ne (w.lk (z.label_sub r hh))]
  exact (w.still hh).ready (eq _ hh)

end Insert

structure Unwrap (I : Problem V K W) (r : State V K W) (z : Site V) (b : V) : Prop
    extends Expand I r b where
  opened : z.Open r
  maximal : b ∈ z.top r

namespace Unwrap
variable (e : Unwrap I r z b)
include e
local notation "s" => r.expand I.f b

theorem focus : Focus I r z := ⟨e.old,e.opened⟩

theorem result : Focus I s z := by
  refine ⟨e.ordinary,?_⟩
  cases z with
  | all => trivial
  | inner h =>
    have hh : h ∈ r.d.cuts := e.opened
    have hb := Dual.mem_below.mp ((Site.mem_top.mp e.maximal).1)
    exact mem_erase.mpr ⟨(e.old.lam.nmem hh hb.1 hb.2).symm,hh⟩

theorem real : z.real s I.f = z.real r I.f := by
  cases z
  · rfl
  exact e.old.lam.reals_trim (erase_subset ..) _

theorem labels : z.labels s = (z.labels r).erase b := by
  cases z with
  | all => rfl
  | inner k =>
    have m : I.f.mate b ∉ r.d.cuts :=
      fun h => e.old.lam.ok.tag (e.old.lam.bank e.cut) (e.old.lam.bank h)
    rw [Site.labels_inner,Site.labels_inner,Dual.below,Dual.below,e.inside]
    change r.d.cuts.erase b ∩ _ = _
    grind

theorem outside : (s).d.cuts \ z.labels s = r.d.cuts \ z.labels r := by
  rw [e.labels]
  change r.d.cuts.erase b \ _ = _
  have := (Site.mem_top.mp e.maximal).1
  grind

theorem space (sp : Space I r z) : Space I s z := by
  unfold Space; rw [e.outside,e.real]; exact sp

theorem still (hk : k ∈ z.labels s) : Keeps I.f r s k := by
  apply e.keeps (z.label_sub _ hk)
  rw [e.labels] at hk
  exact (Site.mem_top.mp e.maximal).2 k (mem_erase.mp hk).2

theorem equip (eq : Equipped I.f r u (z.labels r)) : Equipped I.f s u (z.labels s) := by
  intro k hk
  apply (e.still hk).ready
  rw [e.labels] at hk
  exact eq _ (mem_erase.mp hk).2
end Unwrap

theorem Graft.equip (a : Graft I r b x) (h : b ∈ z.top r) (e : Equipped I.f r u (z.labels r)) :
    Equipped I.f (r.graft b x) u (z.labels (r.graft b x)) := by
  have eq : z.labels (r.graft b x) = z.labels r := by cases z <;> rfl
  rw [eq]
  exact fun k hk => (a.keeps (z.label_sub _ hk) ((Site.mem_top.mp h).2 _ hk)).ready (e k hk)

end LDMI
