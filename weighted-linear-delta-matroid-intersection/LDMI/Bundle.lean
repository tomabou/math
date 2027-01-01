import LDMI.Attach

/-! Wrapping one bare pair or a union of reached blocks. All tests on
preservation of the old forest are reduced to the pre-insertion graph. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {J U : Finset V} {x y i j g k b : V} {t : Wood V}
  {q : Menu V} {lt : V → V → Bool}
set_option linter.unusedSectionVars false

def Extension.front (J : Finset V) (b x : V) (q : Menu V) (lt : V → V → Bool) : Extension V :=
  ⟨J,b,false,x,b,q,lt⟩

structure Bundle (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V)
    (J U : Finset V) (b x g : V) (q : Menu V) (lt : V → V → Bool) : Prop
    extends Insert I r z U b x g where
  forest : Forest I r z t
  act : x ∈ t.active
  lost : J ⊆ t.seen
  full : ∀ k ∈ z.top r, k ∈ U ↔ k ∈ J
  old_keys : ∀ i ∈ t.active, i ∈ U → i ∈ q.keys ∧ t.lt x i ∧ ¬ r.d.Tight r.A x i
  early : ∀ y ∈ t.active, t.lt y x → ∀ i ∈ U, ¬ r.d.Tight r.A y i
  ready : let s := r.wrap I.f (z.sky r) U b x g
          Ready I.f s.d s.A (s.live I.f) b q
  later : Later t.active t.lt q.keys lt
  order : ∀ i ∈ q.keys, ∀ j ∈ q.keys, lt i j = q.lt i j

namespace Bundle
variable (a : Bundle I r z t J U b x g q lt)
include a
local notation "s" => r.wrap I.f (z.sky r) U b x g
local notation "v" => Extension.front J b x q lt
local notation "tip" => I.f.mate b

theorem outside_bag (hk : k ∈ z.top r) (n : k ∉ J) : Disjoint (r.d.bag k) U :=
  (a.seat.part k (z.top_cut _ hk) (a.focus.no_sky (z.top_sub _ hk))).resolve_left
    (fun hs => n ((a.full _ hk).mp (hs (r.d.center k))))

theorem tight_same (hk : k ∈ t.seen) (n : k ∉ J) (hi : i ∈ t.active)
    (hj : j ∈ r.d.bag k) : (s).d.Tight (s).A i j ↔ r.d.Tight r.A i j := by
  have lj := a.old.bag_live (a.forest.cut hk) hj
  have li := a.forest.active_live hi
  have nj := disjoint_left.mp (a.outside_bag (a.forest.seen hk) n) hj
  by_cases ni : i ∈ U
  · have e : (s).d.Tight (s).A j i ↔ r.d.Tight r.A j i := by
      by_contra h
      exact (a.old_keys _ hi ni).2.2 (a.cross_tight lj nj ni h).2
    exact ⟨fun u => r.d.flip a.old.alt (e.mp ((s).d.flip a.alt u)),
      fun u => (s).d.flip a.alt (e.mpr (r.d.flip a.old.alt u))⟩
  rw [Dual.tight_iff,Dual.tight_iff,Edge,a.same li lj (iff_of_false ni nj),a.slack_old li lj]
  rfl

theorem attach : Attach I r s z t v := by
  refine ⟨a.forest,a.result,a.space a.forest.space,a.equip a.forest.equip a.ready,a.roots,a.lost,
    ?_,?_,by simp [Extension.front],?_,?_,?_,?_,?_,a.later,a.order⟩
  · intro h
    exact a.free.1 (a.forest.live h (t.center ..))
  · change z.top s = insert b (z.top r \ J)
    rw [a.top]
    have eq : z.top r \ U = z.top r \ J := by
      ext k; simp only [mem_sdiff]
      exact and_congr_right fun hk => (a.full _ hk).not
    rw [eq]
  · intro k hk _ _
    exact a.q (z.top_cut _ hk)
  · intro k hk _
    exact (a.still (a.forest.label hk)).inside
  · exact fun _ hk n _ hi _ hj => a.tight_same hk n hi hj
  · intro k hk
    have hs := a.forest.seen (a.lost hk)
    have sub := (a.seat.part _ (z.top_cut _ hs) (a.focus.no_sky (z.top_sub _ hs))).resolve_right
      (fun he => disjoint_left.mp he (r.d.center _) ((a.full _ hs).mpr hk))
    unfold Dual.bag
    change insert k _ ⊆ insert b ((s).d.inside b)
    rw [a.inside]
    exact sub.trans ((subset_insert ..).trans (subset_insert ..))
  · intro i hi he
    have h := a.forest.active_live hi
    have n := (Dual.mem_bag.mp he).resolve_left (a.lb h)
    exact (a.old_keys _ hi ((a.iff_in h).mp n)).1

theorem earlier (hy : y ∈ t.active) (ey : t.lt y x) (hi : i ∈ (s).d.bag b) :
    ¬ (s).d.Tight (s).A y i := by
  have ly := a.forest.active_live hy
  have ny : y ∉ U := fun m => a.forest.ord.asymm hy a.act ey (a.old_keys _ hy m).2.1
  have old := a.early _ hy ey
  rcases Dual.mem_bag.mp hi with eq|hi
  · subst i
    exact fun e => old _ a.enter ((a.bud_tight ly).mp e).2
  rw [a.inside,mem_insert] at hi
  rcases hi with eq|hi
  · subst i; exact fun e => ny ((a.tip_tight ly).mp e).1
  intro h
  have n := old _ hi
  have ch : ¬ ((s).d.Tight (s).A y i ↔ r.d.Tight r.A y i) := fun e => n (e.mp h)
  exact old _ a.enter (a.cross_tight ly ny hi ch).1

theorem done : Forest I s z ((v).apply t (s).d) := by
  apply a.attach.build a.act (mem_singleton_self _) a.parent
  · intro i _ hi
    have e := a.ready.keys (show i ∈ q.keys from ‹i ∈ (v).output.keys›)
    exact (a.old_keys _ hi ((a.iff_in (a.forest.active_live hi)).mp e)).2.1
  · simp [Extension.front,Extension.input,Menu.point]
  · change ∀ i ∈ (s).d.inside b, ¬ (s).d.Tight (s).A x i
    rw [a.inside]
    intro i hi he
    rcases mem_insert.mp hi with e|hi
    · subst i; exact a.out ((a.tip_tight a.live).mp he).1
    exact he.1 (a.kill hi)
  exact fun _ hy ey _ hi => a.earlier hy ey hi

end Bundle
end LDMI
