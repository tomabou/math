import LDMI.Width

/-! The step preserves every menu in the search region. An empty
candidate scan gives a proof of infeasibility by weak duality. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h u v : V} {t : Wood V} {d : Dual V W}
  {δ : W}
set_option linter.unusedSectionVars false

namespace Site
variable (z r t δ)
@[simp] theorem labels_move : z.labels (r.move z t δ) = z.labels r := by cases z <;> rfl
@[simp] theorem top_move : z.top (r.move z t δ) = z.top r := by cases z <;> rfl
@[simp] theorem real_move (f : Frame V) : z.real (r.move z t δ) f = z.real r f := by cases z <;> rfl
@[simp] theorem roots_move (f : Frame V) : z.roots (r.move z t δ) f = z.roots r f := by cases z <;> rfl
end Site

namespace Forest
variable (f : Forest I r z t)
include f
local notation "s" => r.move z t δ

theorem move_keeps (hk : k ∈ z.labels r) (δ : W) : Keeps I.f r (r.move z t δ) k := by
  refine ⟨rfl,rfl,fun _ _ => rfl,?_,?_,fun _ _ _ h => h⟩
  · intro h hh p
    have n : h ∉ t.seen := fun g => (Site.mem_top.mp (f.seen g)).2 _ hk (Dual.mem_below.mp hh).2
    rw [f.moving_label (f.below hk hh),Wood.swing,if_neg n,add_zero]; exact p
  intro i hi j hj
  rw [Dual.tight_iff,f.slack_same δ hk hi hj,Dual.tight_iff]
  rfl

theorem move_equip (δ : W) : Equipped I.f (r.move z t δ) t.guide (z.labels (r.move z t δ)) := by
  rw [Site.labels_move]
  exact fun k hk => (f.move_keeps hk δ).ready (f.equip k hk)

theorem move_space (δ : W) : Space I (r.move z t δ) z := by cases z <;> exact f.space

theorem root_shift (hi : i ∈ t.roots) (δ : W) :
    (r.move z t δ).d.a i = r.d.a i - δ := by
  simp [State.move,Wood.deltaA,Wood.swing,hi,f.root_free hi,sub_eq_add_neg]

theorem forward_up (w : Width I r z t δ) (hk : k ∈ t.fwd) : 0 < (s).d.q k := by
  obtain ⟨g,n⟩ := Wood.mem_fwd.mp hk
  rw [f.moving_label (f.label g),Wood.swing,if_pos g,if_neg n]
  exact add_pos_of_nonneg_of_pos (f.valid.pos _ (f.cut g)) w.pos

theorem move_tight_one (hi : i ∈ t.active) (hj : j ∈ z.room r I.f) (nj : ¬t.visited r.d j)
    (e : Edge r.A i j) (m : δ = r.d.slack i j) : (s).d.Tight r.A i j := by
  have n : ¬t.shared r.d i j := fun g => nj
    (f.visited (t.seen_node g.1) (f.inside_area g.1 g.2.2))
  rw [Dual.tight_iff,f.slack_room δ n (f.active_room hi) hj,f.idle δ nj,Wood.drift,
    if_pos (f.outlet_act hi),m,add_zero,add_neg_cancel]
  exact ⟨e,rfl⟩

theorem move_tight_two (hi : i ∈ t.active) (hj : j ∈ t.active) (ne : t.own i ≠ t.own j)
    (e : Edge r.A i j) (m : δ = r.d.slack i j / 2) : (s).d.Tight r.A i j := by
  rw [Dual.tight_iff,f.slack_room δ (fun g => ne (f.share_eq g)) (f.active_room hi)
    (f.active_room hj),Wood.drift,Wood.drift,if_pos (f.outlet_act hi),if_pos (f.outlet_act hj)]
  exact ⟨e,by linarith⟩

theorem entrance_drift (hk : k ∈ t.seen) (hi : i ∈ t.enter r.d k) (δ : W) :
    t.drift r.d δ i = δ := by
  have m := Wood.enter_in hk _ hi
  have n : ¬ t.outlet r.d i := by
    intro o
    have e := o.2
    rw [f.owner (t.seen_node hk) m] at e
    exact disjoint_left.mp (f.parts hk) hi e
  rw [Wood.drift,if_neg n,if_pos (f.visited (t.seen_node hk) m)]

theorem remains (hi : i ∈ t.active) (hk : k ∈ t.seen) (hj : j ∈ t.enter r.d k)
    (δ : W) : (r.move z t δ).d.Tight r.A i j ↔ r.d.Tight r.A i j := by
  rw [Dual.tight_iff,Dual.tight_iff]
  by_cases sh : t.shared r.d i j
  · rw [f.slack_common δ sh]
  rw [f.slack_room δ sh (f.active_room hi) (f.node_in (t.seen_node hk) (Wood.enter_in hk _ hj)),
    f.entrance_drift hk hj,Wood.drift,if_pos (f.outlet_act hi),neg_add_cancel,add_zero]

end Forest

theorem Forest.lower_move (f : Forest I r .all t) (δ : W) :
    (r.move .all t δ).lower I = r.lower I + r.S.card * δ := by
  have e : (r.move .all t δ).d.value r.S = ∑ i ∈ r.S, (r.d.a i - δ) :=
    sum_congr rfl (fun i hi => f.root_shift (by rw [f.roots_eq]; exact hi) δ)
  change I.cost r.F - (r.move .all t δ).d.value r.S = _
  rw [e,sum_sub_distrib,sum_const,nsmul_eq_mul,State.lower,Dual.value]; ring

theorem Halt.no_solution (f : Halt I r z t) (none : ∀ δ, ¬Limit I r z t δ) :
    z = .all ∧ I.Spec Option.none := by
  cases z with
  | inner h => exact False.elim (none _ (.inner rfl))
  | all =>
    refine ⟨rfl,f.toOrdinary.unbounded ?_⟩
    intro c
    let d0 := max 0 (c - r.lower I) + 1
    have hd : 0 < d0 := add_pos_of_nonneg_of_pos (le_max_left ..) zero_lt_one
    have a : 0 < (r.S.card : W) := by exact_mod_cast card_pos.mpr (show r.S.Nonempty from f.running)
    let δ := d0 / r.S.card
    have w : Width I r .all t δ := ⟨div_pos hd a,fun _ e => False.elim (none _ e)⟩
    refine ⟨_,(f.move_correct w).toOrdinary,?_⟩
    rw [f.lower_move]
    unfold δ
    rw [mul_div_cancel₀ _ a.ne']
    unfold d0
    linarith only [le_max_right (0 : W) (c - r.lower I)]

/-- A stop that actually takes a positive step of maximum width. -/
structure Stop (I : Problem V K W) (z : Site V) where
  r : State V K W
  t : Wood V
  δ : W
  halt : Halt I r z t
  w : Width I r z t δ
  hit : Limit I r z t δ

def Stop.next (a : Stop I z) := a.r.move z a.t a.δ

end LDMI
