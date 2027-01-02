import NR15.Tune.Ratio
import NR15.Payments.Fund
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k h m q n R w s y g u v r : ℕ} {t : Stage F}

namespace Design
variable (v₀ : Design)
local notation "Y₀" => v₀.Y R
local notation "P₀" => v₀.P R
local notation "g₀" => v₀.G R
local notation "C" => v₀.K
local notation "d₀" => v₀.d
local notation "D₀" => v₀.D
local notation "A₀" => v₀.a R w
local notation "H₀" => v₀.H R
local notation "M₀" => v₀.M R w
local notation "R₀" => radius t
local notation "U₀" => v₀.G (radius t)
local notation "V₀" => v₀.N (radius t) (span t)
local notation "F₀" => v₀.f (radius t)
local notation "p₀" => v₀.P (radius t)
local notation "L₀" => logs t
open NR15.Payments NR15.Ages NR15.Tenure

theorem log_le (t : Stage F) : logFactor t.rows ≤ logs t := by
  apply logFactor_mono
  unfold span
  omega

theorem tiny : P₀^D₀ ≤ g₀ ∧ P₀ ≤ g₀ := by
  have g := v₀.poly R
  exact ⟨(Nat.pow_le_pow_right (v₀.Ppos _) (show D₀ ≤ D₀+2 by omega)).trans g,
    (Nat.le_self_pow (by omega : D₀+2 ≠ 0) _).trans g⟩

theorem time :
    allowance P₀ d₀ D₀ + 2 ≤ 6*(d₀+1)*g₀^2 := by
  have ⟨a,b⟩ := v₀.tiny (R:=R)
  have e : 1 ≤ g₀ := v₀.Gpos _
  have z := Nat.mul_le_mul (Nat.mul_le_mul b (Nat.le_succ d₀))
    (show 1+P₀^D₀ ≤ 2*g₀ by omega)
  have y : 1 ≤ (d₀+1)*g₀^2 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos e)
  unfold allowance
  rw [show g₀*(d₀+1)*(2*g₀)=2*((d₀+1)*g₀^2) by ring] at z
  rw [mul_assoc 6]
  omega

def coeff0 := 100000000*(v₀.n+1)*(d₀+1)

theorem charge :
    2*denom t v₀.n F₀ p₀ d₀ D₀ ≤ v₀.coeff0 * U₀^13 * L₀ := by
  have g := v₀.Gpos R₀
  have s : 0 < U₀^10 := Nat.pow_pos g
  have l := log_le t
  have p := logs_pos t
  have u := (v₀.tiny (R:=R₀)).1
  have z : p₀^D₀+1 ≤ 2*U₀ := by omega
  have w : F₀+1 ≤ 2*U₀^10 := by unfold f; omega
  have y : logFactor t.rows+1 ≤ 2*L₀ := by omega
  unfold denom bond capital coeff0
  calc
    _ ≤ 2*(8*(50000*(v₀.n+1)*(2*L₀)*(2*U₀^10))*(2*U₀)*(6*(d₀+1)*U₀^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ y) w)) z) (v₀.time (R:=R₀)))
    _ = 38400000*(v₀.n+1)*(d₀+1)*U₀^13*L₀ := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide))))

end Design

end NR15.Tune
