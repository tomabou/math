import NR53.TieLabMeterRestart

/-! Use one common scale for the three classes of middle-band operations. -/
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

def price (δ : ℝ) (u N power logs : ℕ) :=
  (u:ℝ)^power * Interval.rate δ u N * (logFactor N:ℝ)^logs

def total (δ : ℝ) (u N logs : ℕ) (p₀ q₀ : ℝ) :=
  (963513 + 30097*p₀ + 15000*q₀) * price δ u N 20 (logs+3)

theorem phase_units :
    price δ u N 20 e₀ = Route.phaseTime δ (u^12) N * (logFactor N:ℝ)^e₀ := by
  rw [whole_eq,whole,Nat.cast_pow]
  rfl

theorem phase_price (rle : r ≤ N) (e₀ : ℕ) :
    Route.phaseTime δ (u^12) N * (logFactor r:ℝ)^2 * logFactor N ≤
      price δ u N 20 (e₀+3) := by
  rw [phase_units,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · have a : (logFactor r:ℝ) ≤ logFactor N := Nat.cast_le.mpr (logFactor_mono rle)
    have b : (1:ℝ) ≤ logFactor N := Nat.one_le_cast.mpr (logFactor_pos _)
    calc
      _ ≤ (logFactor N:ℝ)^2 * logFactor N := by gcongr
      _ = (logFactor N:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by omega)
  rw [whole_eq]
  unfold Interval.rate Route.multiplier
  positivity

end NR53.Branched.Rescan.Period.Stock.Meter
