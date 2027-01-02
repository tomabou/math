import NR15.Exception.Crew

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w


theorem axes_ok (a v : ℕ) (w : Mem ℕ) : Runs (axisId a w v) a := built _ _
theorem times_ok (a v : ℕ) (κ : Replace.Packet F) (w : Mem ℕ) :
    Runs (timesId a κ w v) κ.1 := built _ _

theorem axis_hit (u : x < a) : mask (ars) x ↔ w x = v := by
  change tab false a (fun j => decide (w j = v)) x = true ↔ _
  simp [tab_in _ _ u]

theorem axis_valid (u : x < count (ars)) : row (ars) x < a ∧ w (row (ars) x) = v :=
  have e := (axes_ok _ _ _).valid x u
  ⟨e.1,(axis_hit e.1).mp e.2⟩

theorem axis_right (u : x < a) (z : w x = v) :
    whereIs (ars) x < count (ars) ∧ row (ars) (whereIs (ars) x) = x :=
  (axes_ok _ _ _).right _ u ((axis_hit u).mpr z)

theorem time_hit (u : t < κ.1) :
    mask (ts) t ↔ val₀ t = v ∧ src t < a := by
  change tab false κ.1 (eligible a κ w v) t = true ↔ _
  simp [tab_in _ _ u,eligible]

theorem time_valid (u : k < count (ts)) :
    row (ts) k < κ.1 ∧ val₀ (row (ts) k) = v ∧ src (row (ts) k) < a :=
  have e := (times_ok _ _ _ _).valid k u
  ⟨e.1,(time_hit e.1).mp e.2⟩

theorem pin_ok (u : k < count (ts)) :
    pivots κ (ars) (ts) k < count (ars) ∧ row (ars) (pivots κ (ars) (ts) k) = src (row (ts) k) := by
  obtain ⟨_,e,m⟩ := time_valid u
  rw [pivots,tab_in _ _ u]
  exact axis_right m e

theorem lead (κ : Replace.Packet F) (w : Mem ℕ) (t : ℕ) :
    first κ w t ↔ ¬ Has κ w t (group κ w t) := by
  have y : Runs (live κ w t) t := built _ _
  have e {k} (u : k < t) : mask (live κ w t) k ↔ group κ w k = group κ w t := by
    change tab false t (fun k => decide (group κ w k = group κ w t)) k = true ↔ _
    simp [tab_in _ _ u]
  rw [first,decide_eq_true_eq]
  constructor
  · rintro c ⟨k,a,r⟩
    exact (Nat.not_lt_zero _ (c ▸ (y.right k a ((e a).mpr r)).1))
  intro h
  by_contra! p
  obtain ⟨u,v⟩ := y.valid 0 (Nat.pos_of_ne_zero p)
  exact h ⟨_,u,(e u).mp v⟩


end NR15.Exception.Crew
