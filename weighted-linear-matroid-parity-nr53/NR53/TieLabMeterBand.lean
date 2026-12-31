import NR53.TieLabMeterCeiling

/-! The complete ordinary and boundary charges for the middle band. -/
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

theorem Tally.band {W : Snapshot r p h}
    (t : Tally A c δ u N P₀ R₀ X Y b j C)
    (uk : 0 < u) (sz : r ≤ u^12) (rle : r ≤ N)
    (full : Completed A K ∅) (init : Prefix A c W X f)
    (gap : 4*NR53.cost c K ≤ W.amount c + 12*r)
    (unmarked : W.marks = ∅) (small : W.vertices ≤ 2*r)
    (ex : j ≤ b.special + 1) (mid : X.live.card ≤ u^8)
    (pd : 0 ≤ P₀) (rd : 0 ≤ R₀) (hp : 0 ≤ p₀) (hq : 0 ≤ q₀)
    (pt : P₀ ≤ p₀*Meter.price δ u N 15 e₀) (rt : R₀ ≤ q₀*Meter.price δ u N 16 e₀) :
    C ≤ total δ u N e₀ p₀ q₀ :=
  (t.paid uk sz full init gap unmarked small ex mid pd rd).trans
    (limit_total rle hp hq pt rt)

end NR53.Branched.Rescan.Period.Stock.Meter
