import LDMI.Seed

/-! Arrival at an existing top flower. One direction uses the in-place
graft, the other keeps the matrix and takes the first tight inlet. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j g k b : V} {t : Wood V} {B : Mat V K}
  {v : Bool}
set_option linter.unusedSectionVars false

def Wood.awake (t : Wood V) (b x g : V) (v : Bool) : Extension V :=
  ⟨∅,b,v,x,g,t.guide b,appendOrder t.active t.lt
    (if v then (Menu.point b).lt else (t.guide b).lt)⟩

structure Awake (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V)
    (b x : V) : Prop where
  forest : Forest I r z t
  top : b ∈ z.top r
  fresh : b ∉ t.seen
  act : x ∈ t.active
  early : ∀ y ∈ t.active, t.lt y x → ∀ i ∈ r.d.bag b, ¬ r.d.Tight r.A y i

namespace Awake
variable (a : Awake I r z t b x)
include a

theorem idle : Disjoint (r.d.bag b) t.active := a.forest.untouched a.top a.fresh
theorem cut : b ∈ r.d.cuts := z.top_cut _ a.top
theorem menu : Ready I.f r.d r.A (r.live I.f) b (t.guide b) :=
  a.forest.equip _ (z.top_sub _ a.top)
theorem pos : 0 < r.d.q b := a.forest.positive b a.top (fun e => a.fresh (Wood.mem_fwd.mp e).1)
theorem no : b ∉ t.nodes := by
  rw [Wood.mem_nodes,a.forest.roots_eq]
  exact not_or.mpr ⟨fun h => a.forest.toFocus.no_root (z.top_sub _ a.top) h (r.d.center _),a.fresh⟩
theorem ext : x ∉ r.d.bag b := disjoint_right.mp a.idle a.act

theorem inlet (hi : i ∈ r.d.bag b) (ni : i ≠ b) (e : Edge r.A x i) :
    i ∈ (t.guide b).keys := by
  have m := (Dual.mem_bag.mp hi).resolve_left ni
  have lx := a.forest.active_live a.act
  have g : i ≠ I.f.mate b := fun p => a.forest.alt.flip e
    (by rw [p]; exact a.forest.toOrdinary.tip_zero a.cut lx a.ext)
  exact a.menu.boundary _ m g _ lx (fun h => a.ext (r.d.under b h)) (a.forest.alt.flip e)

local notation "E" => t.awake b x g v
theorem keys : (E).output.keys ⊆ r.d.bag b := by
  cases v
  · exact a.menu.keys.trans (r.d.under _)
  exact singleton_subset_iff.mpr (r.d.center b)

theorem order : Ordered (E).output.keys (E).output.lt := by
  cases v
  · exact a.menu.order
  exact Menu.point_order _

theorem dis (hi : i ∈ (E).output.keys) : i ∉ t.active := disjoint_left.mp a.idle (a.keys hi)

theorem lt : (E).lt = appendOrder t.active t.lt (E).output.lt := by cases v <;> rfl

theorem attach (o : Ordinary I {r with A := B}) (eq : Equipped I.f {r with A := B} t.guide
    (z.labels {r with A := B}))
    (tight : ∀ i ∈ t.active, ∀ j ∈ r.live I.f, j ∉ r.d.bag b →
      (r.d.Tight B i j ↔ r.d.Tight r.A i j)) :
    Attach I r {r with A := B} z t E := by
  have h : z.top {r with A := B} = z.top r := by cases z <;> rfl
  have q : (E).bud = b := rfl
  refine ⟨a.forest,⟨o,?_⟩,?_,?_,?_,empty_subset _,a.no,?_,fun _ => a.pos,fun _ _ _ _ => rfl,
    fun _ _ _ => rfl,?_,?_,?_,?_,?_⟩
  · cases z <;> exact a.forest.opened
  · cases z <;> exact a.forest.space
  · have m : (E).menu = t.guide b := rfl
    change Equipped _ _ (Function.update t.guide (E).bud (E).menu) _
    rw [q,m,Function.update_eq_self]
    exact eq
  · cases z <;> rfl
  · rw [h]; change _ = insert b (z.top r \ ∅)
    rw [sdiff_empty,insert_eq_of_mem a.top]
  · intro k hk _ i hi j hj
    have n := a.forest.unseen a.top a.fresh (t.seen_node hk)
    rw [Wood.area_seen hk] at n
    exact tight i hi j (a.forest.toOrdinary.bag_live (a.forest.cut hk) hj) (disjoint_right.mp n hj)
  · intro k hk; exact False.elim (notMem_empty _ hk)
  · intro i hi he; exact False.elim (disjoint_left.mp a.idle he hi)
  · rw [a.lt]; exact a.forest.ord.append a.order
  · intro i hi j hj
    rw [a.lt]
    simp [appendOrder,a.dis hi,a.dis hj]

theorem back (nb : ¬r.d.Tight r.A x b) (hg : g ∈ (t.guide b).keys) (e : r.d.Tight r.A x g)
    (first : ∀ i ∈ (t.guide b).keys, r.d.Tight r.A x i → ¬(t.guide b).lt i g) :
    Forest I r z ((t.awake b x g true).apply t r.d) := by
  have h := a.attach (g := g) (v := true) (B := r.A) a.forest.toOrdinary a.forest.equip
    (fun _ _ _ _ _ => Iff.rfl)
  refine h.build a.act hg e (fun _ hi m => False.elim (a.dis hi m)) first ?_ a.early
  intro i hi
  have n : i = b := mem_singleton.mp hi
  subst i; exact nb

theorem graft (e : r.d.Tight r.A x b) : Graft I r b x :=
  ⟨a.forest.toOrdinary,a.cut,a.pos,a.forest.active_live a.act,a.ext,e⟩

theorem front (e : r.d.Tight r.A x b) :
    Forest I (r.graft b x) z ((t.awake b x b false).apply t r.d) := by
  have p := a.graft e
  have ex : ∀ i ∈ t.active, i ∉ r.d.inside b := fun i hi m =>
    disjoint_left.mp a.idle (r.d.under b m) hi
  have h := a.attach (g := b) (v := false) (B := (r.graft b x).A)
    p.ordinary (p.equip a.top a.forest.equip) (by
      intro i hi j _ nj
      simp only [Dual.Tight,Edge,p.outer (ex _ hi) (fun m => nj (r.d.under b m))])
  apply h.build a.act (mem_singleton_self _)
  · change r.d.Tight (r.graft b x).A x b
    rw [Dual.Tight,Edge,p.bud]; exact e
  · exact fun _ hi m => False.elim (a.dis hi m)
  · simp [Wood.awake,Extension.input,Menu.point]
  · intro i hi he; exact he.1 (p.kill hi)
  · intro y hy ey i hi he
    have n := a.early _ hy ey i hi
    rcases Dual.mem_bag.mp hi with eq|hi
    · subst i
      exact n ⟨fun hz => he.1 ((p.bud y).trans hz),he.2⟩
    · have v : ¬(r.d.Tight (r.graft b x).A y i ↔ r.d.Tight r.A y i) :=
        fun u => n (u.mp he)
      exact a.early _ hy ey b (r.d.center b) (p.cross_tight (a.forest.active_live hy) (ex _ hy) hi v).1
end Awake
end LDMI
