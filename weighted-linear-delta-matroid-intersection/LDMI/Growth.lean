import LDMI.Probe

/-! A growth edge selects either a bare pair or an unreached maximal
cut. In the latter case the first admissible inlet is found by a
second ordered scan. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x y i j k h b u v g : V} {z : Site V}
  {ρ : Mat V W} {base : V} {w : Sweep V}
set_option linter.unusedSectionVars false

def Sweep.locate (w : Sweep V) (r : State V K W) (z : Site V) (y : V) :=
  w.select (fun k => k ∈ z.top r ∧ y ∈ r.d.bag k) y

namespace Growth
variable (a : Growth I r z t x y) (f : Forest I r z t)
include a f

theorem core : y ∈ z.core r I.f := by
  have room := a.room
  rw [f.decomp] at room
  exact (mem_union.mp room).resolve_left (fun h => a.fresh (f.visited
    (t.root_node (f.roots_eq.symm ▸ h)) (t.center ..)))

theorem locate (w : Sweep V) (n : y ∉ z.bare r I.f) :
    w.locate r z y ∈ z.top r ∧ y ∈ r.d.bag (w.locate r z y) :=
  w.selected (p := fun k => k ∈ z.top r ∧ y ∈ r.d.bag k) y ((f.cover (a.core f)).resolve_left n)

theorem sprout (hy : y ∈ z.bare r I.f) (hb : b ∈ I.f.bank \ r.d.cuts) :
    Sprout I r z t b x y := by
  refine ⟨f,hb,a.act,hy,a.edge,?_⟩
  intro i hi lt j hj e
  have bare : j ∈ z.bare r I.f := by
    rcases mem_insert.mp hj with q|q
    · rwa [q]
    rw [mem_singleton.mp q]
    exact f.bare_paired.mem hy
  have n : ¬t.visited r.d j := fun m => f.exposed bare m.1 m.2
  exact a.first i j ⟨hi,f.reals (Site.mem_bare.mp bare).1,n,e⟩ lt

theorem awake (hb : b ∈ z.top r) (hy : y ∈ r.d.bag b) : Awake I r z t b x := by
  have ns : b ∉ t.seen := fun e => a.fresh (f.visited (t.seen_node e)
    (by rw [Wood.area_seen e]; exact hy))
  refine ⟨f,hb,ns,a.act,?_⟩
  intro i hi lt j hj e
  have n : ¬t.visited r.d j := fun m => disjoint_left.mp (f.unseen hb ns m.1) hj m.2
  exact a.first i j ⟨hi,f.bag (z.top_sub _ hb) hj,n,e⟩ lt
end Growth

variable [DecidableEq K]

def Sweep.inlet (w : Sweep V) (r : State V K W) (ρ : Mat V W) (t : Wood V) (b x : V) :=
  w.first ((t.guide b).keys.filter fun i => tightAt r ρ x i) (t.guide b).lt b

theorem Awake.reverse (a : Awake I r z t b x) (q : Cache I.f r ρ) (w : Sweep V)
    (hy : y ∈ r.d.bag b) (e : r.d.Tight r.A x y) (n : ¬ r.d.Tight r.A x b) :
    Forest I r z ((t.awake b x (w.inlet r ρ t b x) true).apply t r.d) := by
  have g := a.inlet hy (fun h => n (h ▸ e)) e.1
  have eq : ∀ i ∈ (t.guide b).keys, tightAt r ρ x i ↔ r.d.Tight r.A x i :=
    fun _ hi => q.tight (a.forest.active_live a.act) (a.forest.toOrdinary.body a.cut (a.menu.keys hi))
  have h := w.earliest (S := (t.guide b).keys.filter fun i => tightAt r ρ x i) b (a.menu.order.sub (filter_subset ..))
    ⟨_,mem_filter.mpr ⟨g,(eq _ g).mpr e⟩⟩
  obtain ⟨m,p⟩ := mem_filter.mp h.1
  exact a.back n m ((eq _ m).mp p) (fun i hi ht => h.2 i (mem_filter.mpr ⟨hi,(eq i hi).mpr ht⟩))

end LDMI
