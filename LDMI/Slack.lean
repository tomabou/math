import LDMI.Motion

/-! The cut sum changes by at most two local contributions and one
contribution from the enclosing cut. This is also the formula used to
refresh the distance table. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V} {d : Dual V W}
  {δ : W}
set_option linter.unusedSectionVars false

def Site.toll (z : Site V) (d : Dual V W) (δ : W) (i j : V) : W :=
  match z with
  | .all => 0
  | .inner h => if (i ∈ d.inside h ↔ j ∈ d.inside h) then 0 else δ

def Wood.shared (t : Wood V) (d : Dual V W) (i j : V) :=
  t.own i ∈ t.seen ∧ i ∈ d.inside (t.own i) ∧ j ∈ d.inside (t.own i)

instance (t : Wood V) (i j : V) : Decidable (t.shared d i j) := by unfold Wood.shared; infer_instance

theorem Dual.slack_symm (d : Dual V W) (x y : V) : d.slack x y = d.slack y x := by
  rw [slack,slack,add_comm,d.symm]

namespace Forest
variable (f : Forest I r z t)
include f

theorem common (m : ∃ k ∈ t.seen, i ∈ r.d.inside k ∧ j ∈ r.d.inside k) :
    t.shared r.d i j := by
  obtain ⟨k,hk,g,p⟩ := m
  rw [Wood.shared,f.body_own hk g]; exact ⟨hk,g,p⟩
theorem share_eq (m : t.shared r.d i j) : t.own i = t.own j :=
  (f.body_own m.1 m.2.2).symm

theorem toll_eq (δ : W) (i j : V) :
    (∑ k ∈ r.d.cuts, if z = .inner k then
      (if (i ∈ r.d.inside k ↔ j ∈ r.d.inside k) then 0 else δ) else 0) = z.toll r.d δ i j := by
  cases z with
  | all => simp [Site.toll]
  | inner h =>
    have e : h ∈ r.d.cuts := f.opened
    simp [Site.toll,e]

theorem distance_cross (δ : W) (n : ¬ t.shared r.d i j) :
    (r.move z t δ).d.distance i j =
      r.d.distance i j + (t.due r.d δ i + t.due r.d δ j - z.toll r.d δ i j) := by
  rw [← f.toll_eq,← f.due_eq (Subset.refl r.d.cuts) (fun _ => f.cut),
    ← f.due_eq (Subset.refl r.d.cuts) (fun _ => f.cut)]
  simp only [Dual.distance,show (r.move z t δ).d.cuts = r.d.cuts from rfl,
    show (r.move z t δ).d.inside = r.d.inside from rfl]
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have g : i ∈ r.d.inside k → j ∈ r.d.inside k → t.swing δ k = 0 := by
    intro hi hj
    exact if_neg (show k ∉ t.seen from fun s => n (f.common ⟨k,s,hi,hj⟩))
  simp only [State.move]
  by_cases u0 : i ∈ r.d.inside k <;> by_cases v0 : j ∈ r.d.inside k <;>
    simp [u0,v0] at g ⊢
  grind

theorem distance_common (δ : W) (m : t.shared r.d i j) :
    (r.move z t δ).d.distance i j = r.d.distance i j := by
  have e := t.seen_node m.1
  have hi := f.node_in e (f.inside_area m.1 m.2.1)
  have hj := f.node_in e (f.inside_area m.1 m.2.2)
  simp only [Dual.distance,State.move]
  apply sum_congr rfl
  intro k _
  split
  · rfl
  rename_i n
  have p : z ≠ .inner k := by
    intro eq
    subst z
    exact n (iff_of_true hi hj)
  have q : k ∉ t.seen := by
    intro s
    have g : i ∈ r.d.inside k → k = t.own i := fun h => (f.body_own s h).symm
    have h : j ∈ r.d.inside k → k = t.own i := fun h =>
      (f.body_own s h).symm.trans (f.share_eq m).symm
    exact n ⟨fun u0 => by rw [g u0]; exact m.2.2,fun u0 => by rw [h u0]; exact m.2.1⟩
  simp [Wood.swing,p,q]

theorem slack_common (δ : W) (m : t.shared r.d i j) :
    (r.move z t δ).d.slack i j = r.d.slack i j := by
  rw [Dual.slack,f.distance_common δ m]
  simp [State.move,f.in_shift m.1 m.2.1,f.in_shift m.1 m.2.2,Dual.slack]

theorem slack_cross (δ : W) (n : ¬t.shared r.d i j) :
    (r.move z t δ).d.slack i j = r.d.slack i j +
      (t.drift r.d δ i + t.drift r.d δ j + z.toll r.d δ i j) := by
  rw [Dual.slack,f.distance_cross δ n,← f.drift_eq,← f.drift_eq,Dual.slack]
  simp only [State.move]; ring

theorem slack_room (δ : W) (n : ¬t.shared r.d i j)
    (hi : i ∈ z.room r I.f) (hj : j ∈ z.room r I.f) :
    (r.move z t δ).d.slack i j = r.d.slack i j +
      (t.drift r.d δ i + t.drift r.d δ j) := by
  have g : z.toll r.d δ i j = 0 := by
    cases z
    · rfl
    exact if_pos (iff_of_true hi hj)
  rw [f.slack_cross δ n,g,add_zero]

theorem idle (δ : W) (hi : ¬t.visited r.d i) : t.drift r.d δ i = 0 := by
  rw [Wood.drift,if_neg (fun h => hi (f.outlet_seen h)),if_neg hi]

theorem slack_same (δ : W) (hk : k ∈ z.labels r) (hi : i ∈ r.d.inside k)
    (hj : j ∈ r.d.inside k) : (r.move z t δ).d.slack i j = r.d.slack i j := by
  by_cases sh : t.shared r.d i j
  · exact f.slack_common δ sh
  have inv : ∀ x ∈ r.d.inside k, ¬t.visited r.d x := by
    intro x hx m
    by_cases s : t.own x ∈ t.seen
    · have u0 := m.2
      rw [Wood.area_seen s] at u0
      have sub : r.d.inside k ⊆ r.d.inside (t.own x) := by
        rcases f.toFocus.trich (f.seen s) hk with e|e|e
        · rw [e]
        · exact (f.lam.strict (f.cut s) (z.label_sub _ hk) (Dual.mem_below.mp e).2).1
        exact False.elim (disjoint_left.mp e u0 (r.d.under k hx))
      exact sh (f.common ⟨_,s,sub hi,sub hj⟩)
    have u0 := m.2
    rw [Wood.area_root s,mem_singleton] at u0
    have u1 := f.as_root m.1 s
    rw [f.roots_eq] at u1
    exact f.toFocus.no_root hk u1 (u0 ▸ r.d.under k hx)
  rw [f.slack_room δ sh (f.bag hk (r.d.under _ hi)) (f.bag hk (r.d.under _ hj)),
    f.idle δ (inv _ hi),f.idle δ (inv _ hj),add_zero,add_zero]

theorem slack_outside (hd : 0 ≤ δ) (_hi : i ∈ r.live I.f) (lj : j ∈ r.live I.f) (hj : j ∉ z.room r I.f) :
    r.d.slack i j ≤ (r.move z t δ).d.slack i j := by
  have nj : ¬t.visited r.d j := fun g => hj (f.visited_room g)
  have n : ¬t.shared r.d i j := fun g => nj
    (f.visited (t.seen_node g.1) (f.inside_area g.1 g.2.2))
  rw [f.slack_cross δ n,f.idle δ nj,add_zero]
  apply le_add_of_nonneg_right
  cases z with
  | all => exact False.elim (hj lj)
  | inner h =>
    by_cases he : i ∈ (Site.inner h).room r I.f
    · rw [Site.toll,if_neg (fun m => hj (m.mp he))]
      unfold Wood.drift
      split_ifs <;> linarith
    rw [Site.toll,if_pos (show (i ∈ r.d.inside h ↔ j ∈ r.d.inside h) from iff_of_false he hj),f.idle δ (fun m => he (f.visited_room m)),add_zero]

end Forest
end LDMI
