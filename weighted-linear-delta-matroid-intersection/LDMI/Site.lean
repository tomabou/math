import LDMI.Wrap

/-! A common search interface for the unrestricted problem and the
regeneration of a single flower. The root is not itself a paired point
in the current partition. -/
open Finset
namespace LDMI

set_option linter.unusedSectionVars false
inductive Site (V : Type*) where
  | all
  | inner (h : V)
deriving DecidableEq

variable {V K W : Type*} [DecidableEq V] {f : Frame V} {r : State V K W}
  {z : Site V} {h k i j b : V} {J U P : Finset V}
namespace Site
variable (z r)
def Open : Prop := match z with
  | .all => True
  | .inner h => h ∈ r.d.cuts

def roots (f : Frame V) : Finset V := match z with
  | .all => r.S
  | .inner h => {f.mate h}

def labels : Finset V := match z with
  | .all => r.d.cuts
  | .inner h => r.d.below h

def sky : Finset V := match z with
  | .all => ∅
  | .inner h => r.d.cuts.filter fun k => h ∈ r.d.bag k

def real (f : Frame V) : Finset V := match z with
  | .all => f.real
  | .inner h => r.d.reals f h

def room (f : Frame V) : Finset V := match z with
  | .all => r.live f
  | .inner h => r.d.inside h

def core (f : Frame V) : Finset V := z.real r f ∪ f.aux (z.labels r)
def top : Finset V := r.d.top (z.labels r)
def bare (f : Frame V) : Finset V := z.real r f \ (z.top r).biUnion r.d.bag

@[simp] theorem labels_inner : (inner h).labels r = r.d.below h := rfl
@[simp] theorem roots_all : (all : Site V).roots r f = r.S := rfl
@[simp] theorem roots_inner : (inner h).roots r f = {f.mate h} := rfl
@[simp] theorem real_inner : (inner h).real r f = r.d.reals f h := rfl
@[simp] theorem room_inner : (inner h).room r f = r.d.inside h := rfl

variable {z r}

theorem label_sub (z : Site V) (r : State V K W) : z.labels r ⊆ r.d.cuts := by
  cases z
  · exact Subset.refl _
  exact r.d.below_sub _

theorem top_sub (z : Site V) (r : State V K W) : z.top r ⊆ z.labels r :=
  filter_subset ..
theorem top_cut (z : Site V) (r : State V K W) : z.top r ⊆ r.d.cuts :=
  (z.top_sub r).trans (z.label_sub r)
theorem real_sub (z : Site V) (r : State V K W) (f : Frame V) : z.real r f ⊆ f.real := by
  cases z
  · exact Subset.refl _
  exact inter_subset_left

theorem sky_sub (z : Site V) (r : State V K W) : z.sky r ⊆ r.d.cuts := by
  cases z
  · exact empty_subset _
  exact filter_subset ..

theorem core_sub (z : Site V) (r : State V K W) (f : Frame V) : z.core r f ⊆ f.core r.d.cuts :=
  union_subset_union (z.real_sub r f) (f.aux_mono (z.label_sub r))

@[simp] theorem mem_top : h ∈ z.top r ↔ h ∈ z.labels r ∧ ∀ k ∈ z.labels r, h ∉ r.d.inside k :=
  Dual.mem_top

@[simp] theorem mem_bare : i ∈ z.bare r f ↔ i ∈ z.real r f ∧ ∀ k ∈ z.top r, i ∉ r.d.bag k := by
  simp only [bare,mem_sdiff,mem_biUnion]; grind

end Site

variable [Fintype V] [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W}
set_option linter.unusedSectionVars false

structure Focus (I : Problem V K W) (r : State V K W) (z : Site V) : Prop
    extends Ordinary I r where
  opened : z.Open r

theorem Ordinary.all (o : Ordinary I r) : Focus I r .all := ⟨o,trivial⟩

namespace Focus
variable (a : Focus I r z)
include a

theorem paired : Paired I.f.mate (z.real r I.f) := by
  cases z
  · exact a.lam.ok.paired
  exact a.lam.paired_reals a.opened

theorem core_paired : Paired I.f.mate (z.core r I.f) :=
  a.paired.union (a.lam.ok.aux_paired ((z.label_sub r).trans a.lam.bank))

theorem decomp : z.room r I.f = z.roots r I.f ∪ z.core r I.f := by
  cases z with
  | all => exact union_comm ..
  | inner h =>
    simp only [Site.room_inner,Site.roots_inner,Site.core,Site.real_inner,Site.labels_inner,
      singleton_union]
    exact a.lam.whole a.opened

theorem split : Disjoint (z.roots r I.f) (z.core r I.f) := by
  cases z with
  | all => exact a.toOrdinary.disjoint.symm
  | inner h =>
    have hh : h ∈ r.d.cuts := a.opened
    have n := disjoint_left.mp (a.lam.ok.aux_real a.lam.bank) (I.f.aux_tip hh)
    have m : I.f.mate h ∉ I.f.aux (r.d.below h) := by
      rw [a.lam.ok.tip (a.lam.bank hh) ((r.d.below_sub h).trans a.lam.bank)]
      exact fun he => a.lam.out h hh (Dual.mem_below.mp he).2
    simp only [Site.roots_inner,Site.core,Site.real_inner,Site.labels_inner]
    grind

theorem room_live : z.room r I.f ⊆ r.live I.f := by
  cases z
  · exact Subset.refl _
  exact a.toOrdinary.body a.opened

theorem roots : z.roots r I.f ⊆ z.room r I.f := by rw [a.decomp]; exact subset_union_left
theorem core : z.core r I.f ⊆ z.room r I.f := by rw [a.decomp]; exact subset_union_right
theorem reals : z.real r I.f ⊆ z.room r I.f := subset_union_left.trans a.core

theorem bag (hh : h ∈ z.labels r) : r.d.bag h ⊆ z.room r I.f := by
  cases z with
  | all => exact a.toOrdinary.bag_live hh
  | inner k =>
    obtain ⟨m,n⟩ := Dual.mem_below.mp hh
    exact a.lam.pack a.opened m n

theorem inside_core (hh : h ∈ z.labels r) : r.d.bag h ⊆ z.core r I.f := by
  cases z with
  | all => exact a.lam.sub _ hh
  | inner k =>
    obtain ⟨m,n⟩ := Dual.mem_below.mp hh
    have hk : k ∈ r.d.cuts := a.opened
    have nt : I.f.mate k ∉ r.d.bag h := by
      intro e
      have p := a.lam.pack hk m n ((a.lam.paired h m).mem e)
      rw [a.lam.ok.inv] at p
      exact a.lam.out k hk p
    have u := a.bag hh
    rw [a.decomp,Site.roots_inner] at u
    grind

theorem no_root (hh : h ∈ z.labels r) (hi : i ∈ z.roots r I.f) : i ∉ r.d.bag h :=
  fun e => disjoint_left.mp a.split hi (a.inside_core hh e)

theorem label_down (hh : h ∈ z.labels r) (hk : k ∈ r.d.cuts) (e : k ∈ r.d.inside h) :
    k ∈ z.labels r := by
  cases z with
  | all => exact hk
  | inner b =>
    obtain ⟨m,n⟩ := Dual.mem_below.mp hh
    exact Dual.mem_below.mpr ⟨hk,a.lam.trans a.opened m n e⟩

theorem below (hh : h ∈ z.labels r) : r.d.below h ⊆ z.labels r :=
  fun _ he => a.label_down hh (Dual.mem_below.mp he).1 (Dual.mem_below.mp he).2

theorem no_sky (hh : h ∈ z.labels r) : h ∉ z.sky r := by
  cases z with
  | all => exact notMem_empty _
  | inner b =>
    have l := Dual.mem_below.mp hh
    exact fun e => a.lam.out b a.opened
      (a.lam.pack a.opened l.1 l.2 (mem_filter.mp e).2)

theorem sky_room (hk : k ∈ z.sky r) : z.room r I.f ⊆ r.d.inside k := by
  cases z with
  | all => exact False.elim (notMem_empty _ hk)
  | inner b =>
    obtain ⟨hh,he⟩ := mem_filter.mp hk
    rcases Dual.mem_bag.mp he with e|he
    · subst k; exact Subset.refl _
    exact (a.lam.strict hh a.opened he).1

theorem sky_tip (hk : k ∈ z.sky r) : I.f.mate k ∉ z.core r I.f := by
  cases z with
  | all => exact False.elim (notMem_empty _ hk)
  | inner b =>
    obtain ⟨hh,he⟩ := mem_filter.mp hk
    rcases Dual.mem_bag.mp he with e|he
    · subst k; exact disjoint_left.mp a.split (mem_singleton_self _)
    intro hn
    have m := a.core hn
    rw [Site.room_inner,a.lam.tip_iff a.opened hh] at m
    exact a.lam.out k hh (a.lam.trans hh a.opened he (m.resolve_left
      (a.lam.nmem hh a.opened he).symm))

theorem off (hk : k ∈ r.d.cuts) (sk : k ∉ z.sky r) (nk : k ∉ z.labels r) :
    Disjoint (r.d.bag k) (z.room r I.f) := by
  cases z with
  | all => exact False.elim (nk hk)
  | inner b =>
    have n : b ∉ r.d.bag k := fun e => sk (mem_filter.mpr ⟨hk,e⟩)
    have m : k ∉ r.d.inside b := fun e => nk (Dual.mem_below.mpr ⟨hk,e⟩)
    rw [Dual.mem_bag] at n
    exact (a.lam.disjoint hk a.opened (not_or.mp n).1 (not_or.mp n).2 m).mono_right (r.d.under b)

theorem real_in (hi : i ∈ I.f.real) (m : i ∈ z.room r I.f) : i ∈ z.real r I.f := by
  cases z
  · exact hi
  exact mem_inter.mpr ⟨hi,m⟩

theorem local_real (hh : h ∈ z.labels r) : r.d.reals I.f h ⊆ z.real r I.f := by
  intro i hi
  obtain ⟨he,hs⟩ := Dual.mem_reals.mp hi
  exact a.real_in he (a.bag hh (r.d.under h hs))

theorem top_disj (hh : h ∈ z.top r) (hk : k ∈ z.top r) (n : h ≠ k) :
    Disjoint (r.d.bag h) (r.d.bag k) := a.lam.top_disjoint (z.label_sub r) hh hk n

theorem cover (hi : i ∈ z.core r I.f) :
    i ∈ z.bare r I.f ∨ ∃ h ∈ z.top r, i ∈ r.d.bag h := by
  by_cases m : ∃ h ∈ z.top r, i ∈ r.d.bag h
  · exact .inr m
  left
  have n : ∀ h ∈ z.top r, i ∉ r.d.bag h := by grind
  rw [Site.mem_bare]
  refine ⟨(mem_union.mp hi).resolve_right ?_,n⟩
  intro he
  have g : ∀ k ∈ z.labels r, i ∉ r.d.bag k := by
    intro k hk e
    obtain ⟨h,hh,p⟩ := a.lam.covered (z.label_sub r) hk
    exact n h hh (p e)
  rcases a.lam.ok.aux_iff.mp he with b|b
  · exact g i b (r.d.center i)
  · have m := (a.lam.paired _ (z.label_sub r b)).mem (r.d.center _)
    rw [a.lam.ok.inv] at m
    exact g _ b m

theorem bare_paired : Paired I.f.mate (z.bare r I.f) := by
  refine a.paired.restrict sdiff_subset ?_
  intro i hi
  obtain ⟨e,h⟩ := Site.mem_bare.mp hi
  rw [Site.mem_bare]
  refine ⟨a.paired.mem e,?_⟩
  intro k hk v
  exact h _ hk (a.lam.ok.inv i ▸ (a.lam.paired _ (z.top_cut r hk)).mem v)

theorem seat (sub : U ⊆ z.core r I.f) (p : Paired I.f.mate U)
    (hit : (I.f.real ∩ U).Nonempty)
    (whole : ∀ h ∈ z.top r, r.d.bag h ⊆ U ∨ Disjoint (r.d.bag h) U) :
    Seat I.f r.d (z.sky r) U := by
  refine ⟨sub.trans (z.core_sub ..),p,hit,z.sky_sub _,fun _ hk => sub.trans
    (a.core.trans (a.sky_room hk)),fun _ hk e => a.sky_tip hk (sub e),?_⟩
  intro k hk nk
  by_cases he : k ∈ z.labels r
  · obtain ⟨h,hh,m⟩ := a.lam.covered (z.label_sub r) he
    exact (whole _ hh).imp (fun hs => m.trans hs) (fun hs => hs.mono_left m)
  exact Or.inr ((a.off hk nk he).mono_right (sub.trans a.core))

theorem bare_seat (hi : i ∈ z.bare r I.f) : Seat I.f r.d (z.sky r) {i,I.f.mate i} := by
  have hm := a.bare_paired.mem hi
  have l := (Site.mem_bare.mp hi).1
  have m := (Site.mem_bare.mp hm).1
  refine a.seat (Subset.trans (show ({i,I.f.mate i} : Finset V) ⊆ z.real r I.f by grind)
    subset_union_left) (a.bare_paired.pair hi)
    ⟨i,mem_inter.mpr ⟨z.real_sub _ _ l,mem_insert_self ..⟩⟩ ?_
  intro h hh
  have u := (Site.mem_bare.mp hi).2 _ hh
  have v := (Site.mem_bare.mp hm).2 _ hh
  exact .inr (by grind)

theorem group_seat (sub : J ⊆ z.top r) (ne : J.Nonempty) :
    Seat I.f r.d (z.sky r) (J.biUnion r.d.bag) := by
  refine a.seat (biUnion_subset.mpr fun _ h => a.inside_core (z.top_sub _ (sub h))) ?_ ?_ ?_
  · refine a.core_paired.restrict (biUnion_subset.mpr fun _ h =>
        a.inside_core (z.top_sub _ (sub h))) ?_
    intro i hi
    obtain ⟨k,hk,m⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨k,hk,(a.lam.paired _ (z.top_cut _ (sub hk))).mem m⟩
  · obtain ⟨k,hk⟩ := ne
    obtain ⟨i,hi⟩ := a.lam.hit _ (z.top_cut _ (sub hk))
    obtain ⟨e,m⟩ := Dual.mem_reals.mp hi
    exact ⟨i,mem_inter.mpr ⟨e,mem_biUnion.mpr ⟨k,hk,r.d.under k m⟩⟩⟩
  · intro h hh
    by_cases g : h ∈ J
    · exact .inl (fun i hi => mem_biUnion.mpr ⟨h,g,hi⟩)
    right
    rw [disjoint_left]
    intro i hi he
    obtain ⟨k,hk,m⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (a.top_disj hh (sub hk) (fun e => g (e.symm ▸ hk))) hi m

end Focus
end LDMI
