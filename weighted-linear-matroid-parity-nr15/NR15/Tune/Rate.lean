import NR15.Tune.Charge
import NR15.Tune.Depth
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

/-- Common multiplier of the daily scalar bill. The real-valued
coefficient is used only in the proof. -/
def base (δ c : ℝ) (t : Stage F) := c * ((v₀.G (radius t):ℝ)^100) * Mid.unit δ 12 t

variable {c : ℝ}

theorem base_nn (p : 0 ≤ c) (t : Stage F) : 0 ≤ v₀.base δ c t := by
  unfold base Mid.unit
  positivity

def majorant (c : ℝ) := c * v₀.coeff0 * (↑(v₀.constant^113:ℕ):ℝ)

theorem pay (a : v₀.Ready δ) (p : 0 ≤ c) :
    v₀.base δ c t * (↑(2*denom t v₀.n F₀ p₀ d₀ D₀:ℕ):ℝ) ≤
      v₀.majorant c * Mid.unit (δ+δ) 13 t := by
  have z := v₀.saving a (radius_pos t)
  have y := Nat.cast_le (α:=ℝ) |>.mpr (v₀.charge (t:=t))
  rw [Nat.cast_mul (v₀.coeff0 * _),Nat.cast_mul v₀.coeff0,Nat.cast_pow] at y
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left y (v₀.base_nn p t (δ:=δ))
    _ = (U₀:ℝ)^113*(c*v₀.coeff0*(↑(Late.major R₀):ℝ)^δ*(span t)*(L₀:ℝ)^13) := by
      unfold base Mid.unit
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right z (show 0 ≤
      c*v₀.coeff0*(↑(Late.major R₀):ℝ)^δ*(span t)*(L₀:ℝ)^13 by positivity)
    _ = _ := by
      unfold majorant Mid.unit
      rw [Real.rpow_add (by exact_mod_cast (show 0 < Late.major R₀ from major_pos t))]
      ring

theorem funds {r : Plan F X} (a : v₀.Ready δ) (p : 0 ≤ c)
    (h : ∀ t, r.B t = denom t v₀.n (v₀.f (radius t)) (v₀.P (radius t)) d₀ D₀) :
    ∃ k, r.Admits (v₀.base δ c) (δ+δ) k 13 := by
  obtain ⟨k,b⟩ := exists_nat_gt (v₀.majorant c)
  refine ⟨k,v₀.base_nn p,fun t => ?_⟩
  rw [h]
  exact (v₀.pay a p).trans (mul_le_mul_of_nonneg_right b.le
    (zero_le_one.trans (one_unit (add_pos a.pos a.pos) t _)))

end Design

end NR15.Tune
