import NR53.StackTime
import NR53.ClockRead

/-! Independent reporting for every row on the shared trajectory,
including identically zero trial rows. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}

variable {x' : Cabinet F} {M L k : ℕ}

theorem Walk.zero (j : Walk R x P x') (b : k < x.1.2.1)
    (e : trialRow n x.1 k = 0) : trialRow n x'.1 k = 0 := by
  induction j with
  | stop => exact e
  | @step U H _ D R x v P w _ ih =>
    apply ih b
    rw [w.trial k b,e]
    ext i
    simp only [Peel.ray_at,Guide.pullRow,zero_dotProduct,mul_zero,add_zero]; rfl

def verdict (x : Cabinet F) (L : ℕ) :=
  Trials.report (endBlock x.1.1.1.1.1.1 L (conclude x).1)

end NR53.Front
