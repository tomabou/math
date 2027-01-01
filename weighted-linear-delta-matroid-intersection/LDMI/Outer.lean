import LDMI.Covered

/-! Internal dual motion preserves certificates in outer and disjoint
pending cuts and the route menus of disjoint rebuilt cuts. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x i j k h b : V} {δ : W} {G : Finset V}
set_option linter.unusedSectionVars false

namespace Forest
variable (f : Forest I r (.inner h) t)
include f
local notation "s" => r.move (Site.inner h) t δ

theorem remote_price (hk : k ∈ r.d.cuts) (d : Disjoint (r.d.bag k) (r.d.inside h))
    (hb : b ∈ r.d.below k) : (s).d.q b = r.d.q b := by
  have mem := r.d.under k (Dual.mem_below.mp hb).2
  have ne : b ≠ h := by
    rintro rfl
    have e := f.lam.pack hk f.parent_cut (Dual.mem_below.mp hb).2
    exact disjoint_left.mp d (r.d.under k (e (r.d.under b (f.lam.tip f.parent_cut))))
      (f.lam.tip f.parent_cut)
  exact f.outside_price (fun g => disjoint_left.mp d mem (Dual.mem_below.mp g).2) ne

theorem remote_idle (d : Disjoint (r.d.bag k) (r.d.inside h))
    (hi : i ∈ r.d.inside k) : ¬t.visited r.d i :=
  fun e => disjoint_left.mp d (r.d.under k hi) (f.visited_room e)

theorem remote_menu (hk : k ∈ r.d.cuts) (d : Disjoint (r.d.bag k) (r.d.inside h)) :
    Keeps I.f r s k := by
  refine ⟨rfl,rfl,fun _ _ => rfl,?_,?_,fun _ _ _ p => p⟩
  · intro b hb p
    rw [f.remote_price hk d hb]; exact p
  intro i hi j hj
  have ni := f.remote_idle d hi
  have nj := f.remote_idle d hj
  have n : ¬t.shared r.d i j := fun g =>
    ni (f.visited (t.seen_node g.1) (f.inside_area g.1 g.2.1))
  have eq : (Site.inner h).toll r.d δ i j = 0 := if_pos (iff_of_false
    (disjoint_left.mp d (r.d.under _ hi)) (disjoint_left.mp d (r.d.under _ hj)))
  rw [Dual.tight_iff,Dual.tight_iff,f.slack_cross _ n,f.idle _ ni,f.idle _ nj,eq,
    zero_add,zero_add,add_zero]
  rfl

theorem witness_ancestor (w : Width I r (.inner h) t δ)
    (hk : k ∈ r.d.cuts) (p : h ∈ r.d.inside k)
    (v : Witness I r (.inner k) (I.f.mate k) G x) :
    Witness I s (.inner k) (I.f.mate k) G x := by
  have q : Probe I s (.inner k) (I.f.mate k) G x :=
    ⟨Focus.of_inner (f.move_correct w).toOrdinary hk,v.root,v.sub,v.pairs,v.point,v.reg⟩
  have ne := (f.lam.nmem hk f.parent_cut p).symm
  refine ⟨q,le_antisymm ?_ q.bound⟩
  change (s).d.a (I.f.mate k) + (s).d.value G ≤ (s).d.rate (r.d.below k) x
  rw [f.other_tip hk ne,f.real_value v.real_sub,v.eq]
  exact f.rate_nondecreasing hk p w.pos.le _

theorem seeded_outer (w : Width I r (.inner h) t δ)
    (hk : k ∈ r.d.cuts) (off : k ∉ r.d.below h) (a : Seeded I r k) :
    Seeded I s k := by
  by_cases e : k = h
  · subst k; exact a.move f w
  intro i hi
  obtain ⟨x,hx,G,_,v⟩ := a.get hi
  refine ⟨x,hx,I.f.mate k,G,?_⟩
  by_cases p : h ∈ r.d.inside k
  · exact f.witness_ancestor w hk p v
  have d : Disjoint (r.d.bag k) (r.d.inside h) := f.off hk
    (fun m => by
      have g := (mem_filter.mp m).2
      exact (Dual.mem_bag.mp g).elim (Ne.symm e) p) off
  have eq : ∀ i ∈ r.d.inside k, (s).d.a i = r.d.a i := by
    intro j hj
    change r.d.a j + t.deltaA δ j = _
    rw [(f.idle_delta (f.remote_idle d hj) δ).1,add_zero]
  exact v.other (Focus.of_inner (f.move_correct w).toOrdinary hk) rfl rfl eq
    (fun _ m => f.remote_price hk d m) (fun _ _ => rfl) (fun _ _ _ _ => rfl)

end Forest
end LDMI
