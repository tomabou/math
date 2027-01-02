import NR15.Tune.Inclusion
import NR15.Tune.Ration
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

local notation "m₀" => v₀.M (radius t) w
local notation "β₀" => v₀.B (radius t) w

def allot (δ : ℝ) (t : Stage F) (k : ℕ) :=
  v₀.payrate δ t * (k:ℝ)

theorem nn (p : 0 < δ) (t : Stage F) : 0 ≤ v₀.payrate δ t :=
  v₀.base_nn (zero_le_one.trans (overhead_pos p)) t

theorem allotted (p : 0 < δ) (m : δ ≤ 1) :
    (V₀:ℝ) * (U₀:ℝ)^30 ≤ v₀.payrate δ t := by
  refine le_trans ?_ (v₀.incl p m)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (boost_pos p)) (by positivity)

theorem allot_mono (p : 0 < δ) (b : k ≤ h) :
    v₀.allot δ t k ≤ v₀.allot δ t h :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (v₀.nn p _)

theorem covered (p : 0 < δ) (m : δ ≤ 1) {M B l : ℕ}
    (b : h₀*h₀*M+B*k ≤ U₀^30*l) :
    StaticCost.envelope δ V₀ h₀ M B k ≤ v₀.allot δ t l := by
  refine (boost_cost p).trans ?_
  have z : 0 ≤ boost δ V₀ h₀ := zero_le_one.trans (boost_pos p)
  calc
    _ ≤ boost δ V₀ h₀ * (V₀:ℝ) * ((U₀^30*l:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (by positivity)
    _ = boost δ V₀ h₀ * (V₀:ℝ) * (U₀:ℝ)^30 * l := by push_cast; rw [mul_assoc _ _ (l:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (v₀.incl p m) (by positivity)

theorem full_cost (p : 0 < δ) (m : δ ≤ 1) (B : ℕ) :
    StaticCost.envelope δ V₀ h₀ h₀ B 0 ≤ v₀.allot δ t (R₀*R₀*R₀) := by
  exact v₀.covered p m (by rw [mul_zero,add_zero];exact v₀.whole_est)

theorem scan_cost (p : 0 < δ) (m : δ ≤ 1) (h : i ≤ j+D₀) (s : w ≤ 2*v) :
    StaticCost.envelope δ V₀ h₀ (m₀ i) β₀ k ≤
      v₀.allot δ t (R₀*R₀*side R₀ w*p₀^j + v*k) := by
  apply v₀.covered p m
  rw [mul_add]
  exact Nat.add_le_add (v₀.scan_est h) (v₀.paired_est s)

theorem extra_cost (p : 0 < δ) (m : δ ≤ 1) (h : i ≤ j+D₀) (l : v₀.target R₀ w j ≤ k)
    (B : ℕ) :
    StaticCost.envelope δ V₀ h₀ (m₀ i*m₀ i) B 0 ≤ v₀.allot δ t (R₀*k) := by
  exact v₀.covered p m (by rw [mul_zero,add_zero];exact v₀.hinge_est h l)

end Design

end NR15.Tune
