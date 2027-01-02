import NR53.TieLabMeterSilent

/-! Count period openings and repricings separately using W.6. -/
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
  {l : Answer} {a : Settings} {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}
open scoped Classical
open NR53.Branched.Rounds (bits bits_le bits_lt)
variable {T U : Selection r} {R : Selection p} {n i₀ : ℕ}

variable {P₀ R₀ C C' : ℝ} {s l₀ w₀ s' l₁ w₁ : ℕ}

theorem Windows.count (w : Windows u b l₀ j)
    (uk : 0 < u) (sz : r ≤ u^12)
    (a : b.area + coins b ≤ 15000*r*logFactor r) (ex : j ≤ 97*logFactor r) :
    l₀ ≤ 30097*u^5*logFactor r := by
  have e : j ≤ 97*u^5*logFactor r :=
    ex.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos uk _)))
  refine le_of_mul_le_mul_right ?_ (pow_pos uk 7)
  calc
    _ ≤ 2*b.area + coins b + j*u^7 := w
    _ ≤ 2*(15000*r*logFactor r) + j*u^7 := by omega
    _ ≤ 2*(15000*u^12*logFactor r) + 97*u^5*logFactor r*u^7 := by gcongr
    _ = _ := by ring

theorem repair_count (w : w₀*u^8 ≤ coins b)
    (uk : 0 < u) (sz : r ≤ u^12)
    (a : b.area + coins b ≤ 15000*r*logFactor r) :
    w₀ ≤ 15000*u^4*logFactor r := by
  refine le_of_mul_le_mul_right ?_ (pow_pos uk 8)
  calc
    _ ≤ 15000*r*logFactor r := by omega
    _ ≤ 15000*u^12*logFactor r := by gcongr
    _ = _ := by ring

end NR53.Branched.Rescan.Period.Stock.Meter
