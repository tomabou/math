import NR15.Tune.Scale
import NR15.Tune.Fraction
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
local notation "B₀" => v₀.B R w

def constant := C^D₀ * v₀.ceiling^2

theorem const_pos : 0 < v₀.constant := by
  unfold constant K ceiling jump
  positivity

theorem slow (m₀ : 2 ≤ D₀) (pr : 0 < R) :
    g₀^D₀ ≤ v₀.constant * Late.major R := by
  have e : (D₀+2) * D₀ ≤ d₀*2 := by
    unfold d
    rw [mul_comm _ 2,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have a := Nat.pow_le_pow_right (v₀.Ppos R) e
  rw [pow_mul, pow_mul P₀ d₀] at a
  have h := a.trans (Nat.pow_le_pow_left (v₀.scale pr).2 _)
  rw [mul_pow,sq R] at h
  unfold G constant Late.major
  rw [mul_pow,mul_assoc _ (v₀.ceiling^2)]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))))

theorem absorb {u : ℕ} (m₀ : 2 ≤ D₀) (pr : 0 < R) (e : (u:ℝ) ≤ δ*D₀) :
    (g₀:ℝ)^u ≤ (↑(v₀.constant^u:ℕ):ℝ)*(Late.major R:ℝ)^δ := by
  exact fraction (by omega) v₀.const_pos (v₀.slow m₀ pr)
    (show 0 < Late.major R by unfold Late.major;positivity) e

end Design


end NR15.Tune
