import NR53.TieLabMeterScale

/-! Absorb the opening and repricing counts in the same twentieth power. -/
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

theorem fold_price {i j : ℕ} (rle : r ≤ N) (ij : i+j = 20)
    (hp : 0 ≤ p₀) (ht : P₀ ≤ p₀*price δ u N j e₀) (a : ℕ) :
    ((a*u^i*logFactor r:ℕ):ℝ)*P₀ ≤ a*p₀*price δ u N 20 (e₀+3) := by
  have b : (1:ℝ) ≤ logFactor N := Nat.one_le_cast.mpr (logFactor_pos _)
  have d : (logFactor r:ℝ) ≤ logFactor N := Nat.cast_le.mpr (logFactor_mono rle)
  have z : 0 ≤ Interval.rate δ u N := by unfold Interval.rate Route.multiplier; positivity
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  push_cast
  unfold price
  calc
    _ ≤ a*(u:ℝ)^i*logFactor N*(p₀*((u:ℝ)^j*Interval.rate δ u N*(logFactor N:ℝ)^e₀)) := by
      gcongr
    _ = a*p₀*((u:ℝ)^20*Interval.rate δ u N*(logFactor N:ℝ)^(e₀+1)) := by
      rw [← ij,pow_add,pow_succ]
      ring
    _ ≤ _ := by gcongr; omega

end NR53.Branched.Rescan.Period.Stock.Meter
