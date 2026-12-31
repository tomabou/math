import Rank2.Large.WalkBack
import Mathlib.Tactic.GCongr

/-! Monotonicity in the height of the single retained row. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Run Scheme Elim

variable {n H G b c k : ℕ}

theorem roof_base (h : b ≤ c) : roof n H G b k ≤ roof n H G c k := by
  have hh (d e : ℕ) (he : d ≤ e) : raiseH n H G d ≤ raiseH n H G e := by
    have hu : uBound (4*n) (d+2) ≤ uBound (4*n) (e+2) := by
      unfold uBound schurH multH invH detH vol; gcongr
    have hv : vBound (4*n) (d+2) ≤ vBound (4*n) (e+2) := by
      unfold vBound invH detH vol; gcongr
    have hz : zBound (4*n) (d+2) G ≤ zBound (4*n) (e+2) G := by
      unfold zBound prodH vol; gcongr
    have hl : liftBound (4*n) (d+2) G ≤ liftBound (4*n) (e+2) G := by
      unfold liftBound prodH vol; gcongr
    unfold raiseH limit peakBound mergeBound sBound prodH invH detH vol
    gcongr
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [roof,roof]
    exact hh _ _ ih

theorem Site.step_mono {d m a s u h : ℕ} {T : Type} [Fintype T] (q : LevelKernels d m a s T)
    (hc : b ≤ c) :
    stepPeak q n H G u h b ≤ stepPeak q n H G u h c := by
  dsimp only [stepPeak,Reporter.upper,carryPeak,Detect.peak,rowB]
  gcongr <;> apply roof_base <;> gcongr

end Rank2.Large
