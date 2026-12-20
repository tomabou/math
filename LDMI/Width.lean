import LDMI.Slack

/-! The four possible constraints on a dual step. Only a single point
of the opposite side must be inspected for a prospective growth. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h u v : V} {t : Wood V} {d : Dual V W}
  {δ : W}
set_option linter.unusedSectionVars false

def Site.running (z : Site V) (r : State V K W) : Prop :=
  match z with
  | .all => r.S.Nonempty
  | .inner h => 0 < r.d.q h

structure Reach (I : Problem V K W) (r : State V K W) (z : Site V)
    (t : Wood V) (i j : V) : Prop where
  act : i ∈ t.active
  room : j ∈ z.room r I.f
  fresh : ¬t.visited r.d j
  edge : r.d.Tight r.A i j

structure Halt (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V) : Prop
    extends Forest I r z t where
  running : z.running r
  no_contact : ∀ i j, ¬Contact r t i j
  no_growth : ∀ i j, ¬Reach I r z t i j

inductive Limit (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V) : W → Prop
  | one {i j : V} (act : i ∈ t.active) (room : j ∈ z.room r I.f)
      (idle : ¬t.visited r.d j) (edge : Edge r.A i j) : Limit I r z t (r.d.slack i j)
  | two {i j : V} (left : i ∈ t.active) (right : j ∈ t.active)
      (diff : t.own i ≠ t.own j) (edge : Edge r.A i j) : Limit I r z t (r.d.slack i j / 2)
  | reverse {k : V} (s : k ∈ t.rev) : Limit I r z t (r.d.q k)
  | inner {k : V} (e : z = .inner k) : Limit I r z t (r.d.q k)

structure Width (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V) (δ : W) : Prop where
  pos : 0 < δ
  bound : ∀ w, Limit I r z t w → δ ≤ w

theorem Halt.positive_width (f : Halt I r z t) (e : Limit I r z t δ) : 0 < δ := by
  cases e with
  | one act room idle edge =>
    exact f.valid.pos_slack (f.active_live act) (f.room_live room) edge
      (fun g => f.no_growth _ _ ⟨act,room,idle,g⟩)
  | two left right diff edge =>
    exact div_pos (f.valid.pos_slack (f.active_live left) (f.active_live right) edge
      (fun g => f.no_contact _ _ ⟨left,right,diff,g⟩)) (by norm_num)
  | reverse s => exact f.pos_rev s
  | inner e => subst z; exact f.running

namespace Forest
variable (f : Forest I r z t)
include f
local notation "s" => r.move z t δ

theorem outer_act (hi : t.outlet r.d i) (lj : j ∈ r.live I.f)
    (nj : j ∉ t.area r.d (t.own i)) (e : Edge r.A i j) : i ∈ t.active :=
  f.active hi.1 (f.out_key hi.1 hi.2 lj nj e)

theorem cross_act (hi : t.outlet r.d i) (hj : t.outlet r.d j) (n : ¬t.shared r.d i j)
    (e : Edge r.A i j) : i ∈ t.active ∧ j ∈ t.active ∧ t.own i ≠ t.own j := by
  have diff : t.own i ≠ t.own j := by
    intro g
    have li := hi.2
    have lj := hj.2
    rw [← g] at lj
    rw [Wood.exit] at li lj
    split at li
    · rename_i u
      rw [if_pos u] at lj
      exact n ⟨(Wood.mem_fwd.mp u).1,li,lj⟩
    rename_i u
    rw [if_neg u,mem_singleton] at lj
    exact f.alt.ne e (mem_singleton.mp li |>.trans lj.symm)
  have si := f.outlet_seen hi
  have sj := f.outlet_seen hj
  exact ⟨f.outer_act hi (f.live sj.1 sj.2) (fun m => diff (f.owner si.1 m).symm) e,
    f.outer_act hj (f.live si.1 si.2) (fun m => diff (f.owner sj.1 m)) (f.alt.flip e),diff⟩

theorem one_le (w : Width I r z t δ) (hi : t.outlet r.d i)
    (hj : j ∈ z.room r I.f) (nj : ¬t.visited r.d j) (e : Edge r.A i j) : δ ≤ r.d.slack i j :=
  w.bound _ (.one (f.outer_act hi (f.room_live hj) (fun m => nj (f.visited hi.1 m)) e) hj nj e)

theorem two_le (w : Width I r z t δ) (hi : t.outlet r.d i)
    (hj : t.outlet r.d j) (n : ¬t.shared r.d i j) (e : Edge r.A i j) : δ ≤ r.d.slack i j / 2 := by
  obtain ⟨a,b,g⟩ := f.cross_act hi hj n e
  exact w.bound _ (.two a b g e)

theorem room_ok (w : Width I r z t δ) (hi : i ∈ z.room r I.f)
    (hj : j ∈ z.room r I.f) (e : Edge r.A i j) : 0 ≤ (s).d.slack i j := by
  have ok := f.valid.nn_slack (f.room_live hi) (f.room_live hj) e
  by_cases m : t.shared r.d i j
  · rwa [f.slack_common δ m]
  rw [f.slack_room δ m hi hj]
  have p := w.pos
  by_cases oi : t.outlet r.d i
  · rw [Wood.drift,if_pos oi]
    by_cases oj : t.outlet r.d j
    · rw [Wood.drift,if_pos oj]
      linarith only [f.two_le w oi oj m e]
    rw [Wood.drift,if_neg oj]
    split
    · linarith only [ok]
    rename_i nj
    linarith only [f.one_le w oi hj nj e]
  rw [Wood.drift,if_neg oi]
  by_cases oj : t.outlet r.d j
  · rw [Wood.drift,if_pos oj]
    split
    · linarith only [ok]
    rename_i ni
    rw [r.d.slack_symm]
    linarith only [f.one_le w oj hi ni (f.alt.flip e)]
  rw [Wood.drift,if_neg oj]; split_ifs <;> linarith only [p,ok]

theorem moving_label (hk : k ∈ z.labels r) (δ : W) :
    (r.move z t δ).d.q k = r.d.q k + t.swing δ k := by
  simp [State.move,f.proper hk]

theorem parent_price (m : z = .inner k) (δ : W) :
    (r.move z t δ).d.q k = r.d.q k - δ := by
  have n : k ∉ t.seen := fun e => f.proper (f.label e) m
  simp [State.move,m,Wood.swing,n,sub_eq_add_neg]

theorem price_ok (w : Width I r z t δ) (hk : k ∈ r.d.cuts) : 0 ≤ (s).d.q k := by
  by_cases m : z = .inner k
  · rw [f.parent_price m]; exact sub_nonneg.mpr (w.bound _ (.inner m))
  have u := f.valid.pos k hk
  simp only [State.move,if_neg m,sub_zero,Wood.swing]
  split
  · split
    · rename_i g; rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (w.bound _ (.reverse g))
    exact add_nonneg u w.pos.le
  rwa [add_zero]

theorem move_valid (w : Width I r z t δ) : (s).d.Valid (s).A ((s).live I.f) := by
  refine ⟨fun _ h => f.price_ok w h,?_⟩
  intro i hi j hj e
  apply sub_nonneg.mp
  change 0 ≤ (s).d.slack i j
  have ok := f.valid.nn_slack (show i ∈ r.live I.f from hi) (show j ∈ r.live I.f from hj) e
  by_cases u : j ∈ z.room r I.f
  · by_cases v : i ∈ z.room r I.f
    · exact f.room_ok w v u e
    rw [Dual.slack_symm]; rw [Dual.slack_symm] at ok
    exact ok.trans (f.slack_outside w.pos.le hj hi v)
  exact ok.trans (f.slack_outside w.pos.le hi hj u)

theorem move_correct (w : Width I r z t δ) : Focus I s z := by
  refine ⟨⟨f.good,f.req,f.choice,f.alt,?_,f.repr,?_,f.balanced δ,f.move_valid w⟩,?_⟩
  · exact ⟨f.lam.ok,f.lam.bank,f.lam.out,f.lam.paired,f.lam.sub,f.lam.hit,f.lam.nest⟩
  · exact ⟨f.norm.edge,f.norm.tip,f.norm.bud⟩
  cases z <;> exact f.opened

end Forest
end LDMI
