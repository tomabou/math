import NR15.Tune.Logarithm
import NR15.Flag.RatesEnvelope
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
open NR53.Recovery.Mid.Fir.Fast.Rates (coefficient)
local notation "h₀" => v₀.H (radius t)
local notation "B₀" => v₀.B R w

def overhead (δ : ℝ) := (10:ℝ)^48 * coefficient δ

def boost (δ : ℝ) (N H : ℕ) :=
  (10:ℝ)^20 * coefficient δ * ((logFactor (128*N):ℝ)+1)^3 * (6*(H:ℝ)+1)^(2*δ)

theorem overhead_pos (p : 0 < δ) : 1 ≤ overhead δ :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (NR53.Recovery.Mid.Fir.Fast.Rates.one_le p)

theorem boost_pos (p : 0 < δ) {N H : ℕ} :
    1 ≤ boost δ N H := by
  unfold boost
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (NR53.Recovery.Mid.Fir.Fast.Rates.one_le p)) (one_le_pow₀ ?_)) (Real.one_le_rpow ?_ (by positivity))
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

theorem boost_cost (p : 0 < δ) {N H M B k : ℕ} :
    StaticCost.envelope δ N H M B k ≤ boost δ N H * ↑N * ↑(H*H*M+B*k:ℕ) := by
  have e : 0 ≤ coefficient δ := zero_le_one.trans (NR53.Recovery.Mid.Fir.Fast.Rates.one_le p)
  have y : logFactor (36*N) ≤ logFactor (128*N) := logFactor_mono (by omega)
  rw [StaticCost.factor,boost]
  calc
    _ ≤ (10:ℝ)^20 * coefficient δ * ((logFactor (128*N):ℝ)+1)^3 * (6*(H:ℝ)+1)^(2*δ) *
        ((N:ℝ)*H*H*M+(N:ℝ)*B*k) := by
      gcongr
      norm_num
    _ = _ := by push_cast; ring

end Design

end NR15.Tune
