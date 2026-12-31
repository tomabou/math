import NR53.TieLabMeterSearch

/-! Total middle-band expense at the phase scale with explicit opening and repricing charges. -/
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

def limit (δ : ℝ) (u N r : ℕ) (P₀ R₀ : ℝ) :=
  963513 * Route.phaseTime δ (u^12) N * (logFactor r:ℝ)^2 * logFactor N +
    (30097*u^5*logFactor r:ℕ) * P₀ + (15000*u^4*logFactor r:ℕ) * R₀

theorem allocation_limit (uk : 0 < u) :
    allocation δ u N r P₀ R₀ ≤ limit δ u N r P₀ R₀ := by
  unfold allocation invoice limit feeAt
  refine add_le_add_left (add_le_add_left ?_ _) _
  refine (cash_mono (search_bound uk r)).trans_eq ?_
  rw [whole_eq]
  unfold cash
  push_cast
  ring

theorem Tally.paid {W : Snapshot r p h}
    (t : Tally A c δ u N P₀ R₀ X Y b j C)
    (uk : 0 < u) (sz : r ≤ u^12)
    (full : Completed A K ∅) (init : Prefix A c W X f)
    (gap : 4*NR53.cost c K ≤ W.amount c + 12*r)
    (unmarked : W.marks = ∅) (small : W.vertices ≤ 2*r)
    (ex : j ≤ b.special + 1) (mid : X.live.card ≤ u^8)
    (pd : 0 ≤ P₀) (rd : 0 ≤ R₀) :
    C ≤ limit δ u N r P₀ R₀ :=
  (t.allocated uk sz full init gap unmarked small ex mid pd rd).trans (allocation_limit uk)

end NR53.Branched.Rescan.Period.Stock.Meter
