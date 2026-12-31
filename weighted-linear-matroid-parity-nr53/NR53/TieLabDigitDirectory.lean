import NR53.TieLabDigitRun
import NR53.TightLimit
import NR53.LapwingOuterWeights

/-! Changing the depth argument by one costs only a fixed factor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (t : Phase.Trial F)
    (e : Guard.Kit F δ) (z : Solver F δ)

theorem one_depth {a b : ℕ} (y : 0 < b) (h : logFactor a ≤ 8*logFactor (4*b)) :
    logFactor (a+1) ≤ 120*logFactor b := by
  by_cases p : a = 0
  · have x := logFactor_mono (show a+1 ≤ b by omega)
    omega
  have s := logFactor_scale (k:=2) (n:=a) (m:=a+1) (by omega)
  have q := logFactor_scale (k:=4) (n:=b) (m:=4*b) le_rfl
  omega

theorem board_log (b : Board F)
    (g : Good t.task (weights t) (root t) (span t) b) :
    logFactor (Front.heightSum (Branched.start b.2.2.1.1 0)+1) ≤ 120*logFactor t.maxSpan :=
  one_depth (by have := span_enough t;unfold span at this;omega) g.depth

/-! Directory compilation is bounded by area times the short search cost. -/
section
open Phys.Bands

theorem board_compile (b : Board F)
    (g : Good t.task (weights t) (root t) (span t) b) :
    Level.rate (Branched.start b.2.2.1.1 0) ≤ 240*Rounds.directoryTime t := by
  let f := Branched.start b.2.2.1.1 0
  have h := limit_height (z:=b.2) g.full g.labels g.ready.valid.basis
  have w := g.room.span
  have p := t.starts.pos
  have k : Level.capacity f ≤ 2*t.maxRow := by
    change 5*height b.2+2 ≤ _
    unfold Trial.maxRow
    omega
  have N : Level.width f + Level.count f + 1 ≤ t.maxSpan := by
    change width b.2 + height b.2 + 1 ≤ _
    unfold span Trial.maxSpan spanSize at *
    omega
  have y : Level.scanRate f ≤ (t.maxSpan:ℝ) := by
    unfold Level.scanRate
    exact_mod_cast N
  have d := board_log t b g
  have z₀ : 0 ≤ Level.scanRate f := zero_le_one.trans (Level.scan_ge f)
  have p₀ : (Level.capacity f:ℝ) ≤ 2*t.maxRow := by exact_mod_cast k
  have p₁ : (logFactor (Front.heightSum f+1):ℝ) ≤ 120*logFactor t.maxSpan := by exact_mod_cast d
  refine le_trans (b:=(2*t.maxRow:ℝ)*((120*logFactor t.maxSpan:ℝ)*t.maxSpan)) ?_ ?_
  · exact mul_le_mul p₀ (mul_le_mul p₁ y z₀ (by positivity))
      (mul_nonneg (by positivity) z₀) (by positivity)
  unfold Rounds.directoryTime Trial.unitArea
  exact le_of_eq (by ring)

end

end NR53.Branched.Rescan.Outer
