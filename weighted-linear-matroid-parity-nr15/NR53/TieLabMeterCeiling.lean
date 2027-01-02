import NR53.TieLabMeterPrice
import NR53.TieLabFeedPower

/-! The opening scale and the actual R.4 ceiling fit the chosen prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock.Meter
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F]
  {k u N r p h j : ℕ} {δ : ℝ} {z : Request F}
  {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : NR53.Counts} {x y : List (Request F)} {K : Selection p}

variable {t i j₀ L z₀ : ℕ} {d : Bool} {sig : Ticket}
  {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}
open scoped Classical
open NR53.Branched.Rounds (bits bits_le bits_lt)
variable {T U : Selection r} {R : Selection p} {n i₀ : ℕ}

variable {P₀ R₀ C C' : ℝ} {s l₀ w₀ s' l₁ w₁ : ℕ}
variable {e₀ : ℕ} {p₀ q₀ : ℝ}

theorem rate_basic (uk : 0 < u) (de : 0 ≤ δ) :
    N*(logFactor N:ℝ)^2 ≤ Interval.rate δ u N := by
  have p : (1:ℝ) ≤ ↑(u^12:ℕ) := Nat.one_le_cast.mpr (pow_pos uk _)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_rpow p de)) (by positivity)

theorem repair_price (uk : 0 < u) (de : 0 ≤ δ) (e N : ℕ) :
    Renew.Feed.ceiling e u N ≤ (41020*(8:ℝ)^e)*price δ u N 16 e := by
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rate_basic (N:=N) uk de) (by positivity : 0 ≤ (u:ℝ)^16))
    (by positivity : 0 ≤ (logFactor N:ℝ)^e)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
  unfold Renew.Feed.ceiling Renew.Feed.amountDue Renew.Feed.basic
  rw [mul_pow]
  exact le_of_eq (by ring)

end NR53.Branched.Rescan.Period.Stock.Meter
