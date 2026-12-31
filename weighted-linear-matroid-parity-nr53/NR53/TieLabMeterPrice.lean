import NR53.TieLabMeterFold

/-! An explicit phase bound for any admissible boundary and observation prices. -/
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

theorem limit_total (rle : r ≤ N) (hp : 0 ≤ p₀) (hq : 0 ≤ q₀)
    (pt : P₀ ≤ p₀*price δ u N 15 e₀) (rt : R₀ ≤ q₀*price δ u N 16 e₀) :
    limit δ u N r P₀ R₀ ≤ total δ u N e₀ p₀ q₀ := by
  have a := mul_le_mul_of_nonneg_left (phase_price (δ:=δ) (u:=u) rle e₀)
    (by norm_num : (0:ℝ) ≤ 963513)
  have d := fold_price rle (by decide : 5 + 15 = 20) hp pt 30097
  have f := fold_price rle (by decide : 4 + 16 = 20) hq rt 15000
  unfold total limit
  refine le_trans ?_ ((add_le_add (add_le_add a d) f).trans_eq ?_)
  · simp only [mul_assoc,le_refl]
  push_cast
  ring

end NR53.Branched.Rescan.Period.Stock.Meter
