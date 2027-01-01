import LDMI.Layer

/-! A search forest at a single layer. A reached block is named by its
root or by its bud. Parent pointers are active points, so a strict decrease
in the active order certifies acyclicity. -/

open Finset
namespace LDMI

structure Wood (V : Type*) where
  guide : V → Menu V
  roots : Finset V
  seen : Finset V
  rev : Finset V
  par : V → V
  ent : V → V
  own : V → V
  active : Finset V
  lt : V → V → Bool

variable {V K W : Type*} [DecidableEq V] {t : Wood V} {k h i j x y : V}
  {d : Dual V W} {A : Mat V K} {P : Finset V} {u : Menu V}
set_option linter.unusedSectionVars false
namespace Wood

variable (t)
def nodes := t.roots ∪ t.seen
def fwd := t.seen \ t.rev
def area (d : Dual V W) (k : V) := if k ∈ t.seen then d.bag k else {k}
def exit (d : Dual V W) (k : V) := if k ∈ t.fwd then d.inside k else {k}
def enter (d : Dual V W) (k : V) := if k ∈ t.rev then d.inside k else {k}
def output (k : V) := if k ∈ t.fwd then t.guide k else Menu.point k
def input (k : V) := if k ∈ t.rev then t.guide k else Menu.point k
def bucket (k : V) := (t.output k).keys
def inlet (k : V) := (t.input k).keys
def up (i : V) := t.par (t.own i)

variable {t}
@[simp,grind =] theorem mem_nodes : k ∈ t.nodes ↔ k ∈ t.roots ∨ k ∈ t.seen := mem_union
@[simp,grind =] theorem mem_fwd : k ∈ t.fwd ↔ k ∈ t.seen ∧ k ∉ t.rev := mem_sdiff

theorem seen_node (t : Wood V) : t.seen ⊆ t.nodes := subset_union_right
theorem root_node (t : Wood V) : t.roots ⊆ t.nodes := subset_union_left
theorem area_seen (hk : k ∈ t.seen) (d : Dual V W) : t.area d k = d.bag k := if_pos hk
theorem area_root (hk : k ∉ t.seen) (d : Dual V W) : t.area d k = {k} := if_neg hk
theorem center (t : Wood V) (d : Dual V W) (k : V) : k ∈ t.area d k := by
  unfold area; split <;> simp

theorem exit_in (t : Wood V) (d : Dual V W) (k : V) : t.exit d k ⊆ t.area d k := by
  unfold exit area; split <;> split <;> grind

theorem enter_in (hk : k ∈ t.seen) (d : Dual V W) : t.enter d k ⊆ t.area d k := by
  rw [area_seen hk]; unfold enter; split <;> grind

theorem parts (hk : k ∈ t.seen) (d : Dual V W) : t.area d k = t.enter d k ∪ t.exit d k := by
  by_cases n : k ∈ t.rev <;> simp [area,enter,exit,hk,n,Dual.bag]

theorem single (hk : k ∉ t.fwd) : t.output k = Menu.point k := if_neg hk
theorem tip (hk : k ∈ t.fwd) : t.output k = t.guide k := if_pos hk
theorem heads (hk : k ∈ t.rev) : t.input k = t.guide k := if_pos hk
theorem stem (hk : k ∉ t.rev) : t.input k = Menu.point k := if_neg hk

theorem bucket_single (hk : k ∉ t.fwd) : t.bucket k = {k} := by rw [bucket,single hk]; rfl
theorem inlet_single (hk : k ∉ t.rev) : t.inlet k = {k} := by rw [inlet,stem hk]; rfl
theorem bucket_fwd (hk : k ∈ t.fwd) : t.bucket k = (t.guide k).keys := by rw [bucket,tip hk]
theorem inlet_rev (hk : k ∈ t.rev) : t.inlet k = (t.guide k).keys := by rw [inlet,heads hk]

end Wood

theorem Menu.point_order (k : V) : Ordered (Menu.point k).keys (Menu.point k).lt := by
  constructor <;> simp [Menu.point]
theorem Menu.self (h : Ordered u.keys u.lt) (hx : x ∈ u.keys) : x ∈ u.suffix x :=
  mem_suffix.mpr ⟨hx,h.irrefl _ hx⟩

variable [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]

/-- Conditions on a reached block, including its location table. -/
structure Located (t : Wood V) (d : Dual V W) (k : V) : Prop where
  own : ∀ i ∈ t.area d k, t.own i = k
  keys : ∀ i ∈ t.area d k, i ∈ t.active ↔ i ∈ t.bucket k
  order : ∀ i ∈ t.bucket k, ∀ j ∈ t.bucket k, t.lt i j = (t.output k).lt i j

structure Parent (t : Wood V) (d : Dual V W) (A : Mat V K) (k : V) : Prop where
  act : t.par k ∈ t.active
  entry : t.ent k ∈ t.inlet k
  edge : d.Tight A (t.par k) (t.ent k)
  before : ∀ i ∈ t.bucket k, t.lt (t.par k) i
  first : ∀ i ∈ t.inlet k, d.Tight A (t.par k) i → ¬(t.input k).lt i (t.ent k)
  noexit : ∀ i ∈ t.exit d k, ¬d.Tight A (t.par k) i
  earlier : ∀ x ∈ t.active, t.lt x (t.par k) → ∀ i ∈ t.area d k, ¬d.Tight A x i

variable [Fintype V] {I : Problem V K W} {r : State V K W} {z : Site V}

structure Forest (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V) : Prop
    extends Focus I r z where
  space : Space I r z
  equip : Equipped I.f r t.guide (z.labels r)
  roots_eq : t.roots = z.roots r I.f
  seen : t.seen ⊆ z.top r
  rev : t.rev ⊆ t.seen
  positive : ∀ k ∈ z.top r, k ∉ t.fwd → 0 < r.d.q k
  loc : ∀ k ∈ t.nodes, Located t r.d k
  act : ∀ i ∈ t.active, t.own i ∈ t.nodes ∧ i ∈ t.area r.d (t.own i)
  ord : Ordered t.active t.lt
  parent : ∀ k ∈ t.seen, Parent t r.d r.A k

namespace Forest

variable (a : Forest I r z t)
include a

theorem no_root (hk : k ∈ t.seen) : k ∉ t.roots := by
  rw [a.roots_eq]
  exact fun e => a.toFocus.no_root (z.top_sub r (a.seen hk)) e (r.d.center k)
theorem root_free (hk : k ∈ t.roots) : k ∉ t.seen := fun e => a.no_root e hk
theorem as_root (hk : k ∈ t.nodes) (n : k ∉ t.seen) : k ∈ t.roots :=
  (Wood.mem_nodes.mp hk).resolve_right n
theorem label (hk : k ∈ t.seen) : k ∈ z.labels r := z.top_sub _ (a.seen hk)
theorem cut (hk : k ∈ t.seen) : k ∈ r.d.cuts := z.label_sub _ (a.label hk)
theorem ready (hk : k ∈ t.seen) : Ready I.f r.d r.A (r.live I.f) k (t.guide k) :=
  a.equip k (a.label hk)
theorem node_in (hk : k ∈ t.nodes) : t.area r.d k ⊆ z.room r I.f := by
  by_cases e : k ∈ t.seen
  · rw [Wood.area_seen e]; exact a.toFocus.bag (a.label e)
  rw [Wood.area_root e,singleton_subset_iff]
  apply a.toFocus.roots
  rw [← a.roots_eq]; exact a.as_root hk e

theorem live (hk : k ∈ t.nodes) : t.area r.d k ⊆ r.live I.f :=
  (a.node_in hk).trans a.room_live

theorem disjoint (hk : k ∈ t.nodes) (hh : h ∈ t.nodes) (n : k ≠ h) :
    Disjoint (t.area r.d k) (t.area r.d h) := by
  rw [disjoint_left]
  exact fun i hi he => n (((a.loc k hk).own i hi).symm.trans ((a.loc h hh).own i he))

theorem parts (hk : k ∈ t.seen) : Disjoint (t.enter r.d k) (t.exit r.d k) := by
  have h := a.lam.out k (a.cut hk)
  by_cases n : k ∈ t.rev <;> simp [Wood.enter,Wood.exit,hk,h,n]

theorem bucket (_hk : k ∈ t.nodes) : t.bucket k ⊆ t.exit r.d k := by
  by_cases n : k ∈ t.fwd
  · rw [Wood.bucket_fwd n,Wood.exit,if_pos n]
    exact (a.ready (Wood.mem_fwd.mp n).1).keys
  rw [Wood.bucket_single n,Wood.exit,if_neg n]

theorem inlet (hk : k ∈ t.seen) : t.inlet k ⊆ t.enter r.d k := by
  by_cases n : k ∈ t.rev
  · rw [Wood.inlet_rev n,Wood.enter,if_pos n]
    exact (a.ready hk).keys
  rw [Wood.inlet_single n,Wood.enter,if_neg n]

theorem bucket_in (hk : k ∈ t.nodes) : t.bucket k ⊆ t.area r.d k :=
  (a.bucket hk).trans (t.exit_in ..)

theorem inlet_in (hk : k ∈ t.seen) : t.inlet k ⊆ t.area r.d k :=
  (a.inlet hk).trans (Wood.enter_in hk _)

theorem owner (hk : k ∈ t.nodes) (hi : i ∈ t.area r.d k) : t.own i = k :=
  (a.loc k hk).own i hi

theorem reach (hi : i ∈ t.active) : t.own i ∈ t.nodes := (a.act i hi).1
theorem home (hi : i ∈ t.active) : i ∈ t.area r.d (t.own i) := (a.act i hi).2
theorem active_room : t.active ⊆ z.room r I.f := fun _ hi => a.node_in (a.reach hi) (a.home hi)
theorem active_live : t.active ⊆ r.live I.f := a.active_room.trans a.room_live
theorem active (hk : k ∈ t.nodes) : t.bucket k ⊆ t.active :=
  fun i hi => ((a.loc k hk).keys i (a.bucket_in hk hi)).mpr hi
theorem own_bucket (hk : k ∈ t.nodes) (hi : i ∈ t.bucket k) : t.own i = k :=
  a.owner hk (a.bucket_in hk hi)
theorem own_inlet (hk : k ∈ t.seen) (hi : i ∈ t.inlet k) : t.own i = k :=
  a.owner (t.seen_node hk) (a.inlet_in hk hi)
theorem key (hi : i ∈ t.active) : i ∈ t.bucket (t.own i) :=
  ((a.loc _ (a.reach hi)).keys i (a.home hi)).mp hi
theorem at_exit (hi : i ∈ t.active) : i ∈ t.exit r.d (t.own i) :=
  a.bucket (a.reach hi) (a.key hi)
theorem root_own (hi : i ∈ t.roots) : t.own i = i := a.owner (t.root_node hi) (t.center ..)
theorem entry_not (hk : k ∈ t.seen) (hi : i ∈ t.enter r.d k) : i ∉ t.active :=
  fun e => disjoint_left.mp (a.parts hk) hi
    (by have m := a.at_exit e; rw [a.owner (t.seen_node hk) (Wood.enter_in hk _ hi)] at m; exact m)
theorem up_active (_hi : i ∈ t.active) (hk : t.own i ∈ t.seen) : t.up i ∈ t.active :=
  (a.parent _ hk).act
theorem earlier (hi : i ∈ t.active) (hk : t.own i ∈ t.seen) : t.lt (t.up i) i :=
  (a.parent _ hk).before _ (a.key hi)
theorem par_out (hk : k ∈ t.seen) : t.par k ∉ t.area r.d k := by
  intro e
  have p := a.parent k hk
  exact a.ord.irrefl _ p.act (p.before _ (((a.loc k (t.seen_node hk)).keys _ e).mp p.act))

theorem out_order (_hk : k ∈ t.nodes) : Ordered (t.bucket k) (t.output k).lt := by
  by_cases hf : k ∈ t.fwd
  · rw [Wood.bucket_fwd hf,Wood.tip hf]
    exact (a.ready (Wood.mem_fwd.mp hf).1).order
  rw [Wood.bucket_single hf,Wood.single hf]
  exact Menu.point_order _

theorem in_order (hk : k ∈ t.seen) : Ordered (t.inlet k) (t.input k).lt := by
  by_cases hf : k ∈ t.rev
  · rw [Wood.inlet_rev hf,Wood.heads hf]
    exact (a.ready hk).order
  rw [Wood.inlet_single hf,Wood.stem hf]
  exact Menu.point_order _

theorem pos_rev (hk : k ∈ t.rev) : 0 < r.d.q k :=
  a.positive _ (a.seen (a.rev hk)) (fun e => (Wood.mem_fwd.mp e).2 hk)

theorem unseen (hk : k ∈ z.top r) (nk : k ∉ t.seen) (hh : h ∈ t.nodes) :
    Disjoint (r.d.bag k) (t.area r.d h) := by
  by_cases hs : h ∈ t.seen
  · rw [Wood.area_seen hs]
    exact a.toFocus.top_disj hk (a.seen hs) (fun e => nk (e.symm ▸ hs))
  have hr := a.as_root hh hs
  rw [a.roots_eq] at hr
  rw [Wood.area_root hs,disjoint_singleton_right]
  exact a.toFocus.no_root (z.top_sub _ hk) hr

theorem untouched (hk : k ∈ z.top r) (nk : k ∉ t.seen) : Disjoint (r.d.bag k) t.active :=
  disjoint_left.mpr fun _ hi e => disjoint_left.mp (a.unseen hk nk (a.reach e)) hi (a.home e)

theorem exposed (hi : i ∈ z.bare r I.f) (hh : h ∈ t.nodes) : i ∉ t.area r.d h := by
  by_cases hs : h ∈ t.seen
  · rw [Wood.area_seen hs]
    exact (Site.mem_bare.mp hi).2 _ (a.seen hs)
  have hr := a.as_root hh hs
  rw [a.roots_eq] at hr
  rw [Wood.area_root hs,mem_singleton]
  exact fun e => disjoint_left.mp a.toFocus.split (e.symm ▸ hr)
    (mem_union_left _ (Site.mem_bare.mp hi).1)

theorem bare_idle (hi : i ∈ z.bare r I.f) : i ∉ t.active :=
  fun e => a.exposed hi (a.reach e) (a.home e)

theorem boundary (hk : k ∈ t.seen) (hi : i ∈ r.d.inside k)
    (hj : j ∈ r.live I.f) (nj : j ∉ t.area r.d k) (e : Edge r.A i j) :
    i ∈ (t.guide k).keys := by
  rw [Wood.area_seen hk] at nj
  have ne : i ≠ I.f.mate k := fun u => e (by rw [u]; exact a.toOrdinary.tip_zero (a.cut hk) hj nj)
  exact (a.ready hk).boundary i hi ne j hj (fun n => nj (r.d.under k n)) e

theorem out_key (_hk : k ∈ t.nodes) (hi : i ∈ t.exit r.d k)
    (hj : j ∈ r.live I.f) (nj : j ∉ t.area r.d k) (e : Edge r.A i j) : i ∈ t.bucket k := by
  by_cases m : k ∈ t.fwd
  · rw [Wood.exit,if_pos m] at hi
    rw [Wood.bucket_fwd m]
    exact a.boundary (Wood.mem_fwd.mp m).1 hi hj nj e
  rw [Wood.bucket_single m]; rwa [Wood.exit,if_neg m] at hi

theorem in_key (hk : k ∈ t.seen) (hi : i ∈ t.enter r.d k)
    (hj : j ∈ r.live I.f) (nj : j ∉ t.area r.d k) (e : Edge r.A i j) : i ∈ t.inlet k := by
  by_cases m : k ∈ t.rev
  · rw [Wood.enter,if_pos m] at hi
    rw [Wood.inlet_rev m]
    exact a.boundary hk hi hj nj e
  rw [Wood.inlet_single m]; rwa [Wood.enter,if_neg m] at hi

theorem early_no (hk : k ∈ t.seen) (hi : i ∈ t.active) (hj : j ∈ t.area r.d k)
    (e : r.d.Tight r.A i j) : ¬t.lt i (t.par k) :=
  fun n => (a.parent _ hk).earlier i hi n j hj e

theorem inhospitable (hk : k ∈ t.seen) (hi : i ∈ t.active)
    (hj : j ∈ t.exit r.d k) (e : r.d.Tight r.A i j) : t.lt (t.par k) i := by
  have u := a.early_no hk hi (t.exit_in _ _ hj) e
  have n : t.par k ≠ i := fun he => (a.parent _ hk).noexit _ hj (by rw [he]; exact e)
  exact (a.ord.trich _ (a.parent _ hk).act _ hi n).resolve_right u

theorem enter_key (hk : k ∈ t.seen) (hi : i ∈ t.area r.d k)
    (e : r.d.Tight r.A (t.par k) i) : i ∈ (t.input k).suffix (t.ent k) := by
  rw [Wood.parts hk,mem_union] at hi
  have hin := hi.resolve_right (fun he => (a.parent _ hk).noexit i he e)
  have m := a.in_key hk hin (a.active_live (a.parent _ hk).act)
    (a.par_out hk) (a.alt.flip e.1)
  exact Menu.mem_suffix.mpr ⟨m,(a.parent _ hk).first i m e⟩

end Forest

end LDMI
