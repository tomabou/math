import NR53.StreakRise

/-! At most eight new runs per axis on average over any one walk, without a height or an elapsed time restriction. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}

open Phys.Reader.Collect Phys.Roll

theorem Walk.runs_le {y : Cabinet F} (m : Walk R x P y) (k : ℕ)
    (init : runs n (Phys.Roll.layer x) ≤ k)
    (enter : ∀ w : Look R x P, runs n (Phys.Roll.layer (hopBack x)) + w.runCredit ≤ k) :
    runs n (Phys.Roll.layer y) ≤ k := by
  induction m with
  | stop => exact init
  | step w _ ih =>
    have h := enter w
    refine ih (by omega) ?_
    intro v
    have a := v.more_runs
    have b := w.pays_runs v
    omega

theorem Walk.runs_bound {y : Cabinet F} (m : Walk R x P y) :
    runs n (Phys.Roll.layer y) ≤ runs n (Phys.Roll.layer x) + 8*n := by
  apply m.runs_le _ (Nat.le_add_right _ _)
  intro w
  have z := w.credit_le
  have c : w.newPins.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ w.newPins
  have y := w.more_runs
  omega

end NR53.Front
