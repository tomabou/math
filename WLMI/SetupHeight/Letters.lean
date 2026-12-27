import WLMI.SetupHeight.JetInputs
import WLMI.SetupHeight.MixInput

/-! # Nonlinear operands of the alphabet-preparation code -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace WLMI.Setup
open History Twin BodyHeight WeightBits PivotBits.TraceCheck LV WLMI.Uniform WLMI.Flag
variable {r n k l : ℕ} {x : V} {a b : Twin.Tree}

theorem times_right (ha : OK k a x) (hb : plain b = true) (hx : Small k (out b x)) :
    OK k (.seq (.pair a b) (.atom .kmul)) x := by
  apply PivotBits.TraceCheck.seq
  · exact PivotBits.TraceCheck.pair ha (free hb)
  rw [out_pair]
  apply atom
  exact min_le_of_right_le hx

theorem nudge_bound {y : ℚ} (h : magnitude y ≤ 2^k) (j : magnitude (y+1) ≤ 2^k) :
    OK k (tree (nudgeCode (K:=ℚ)).program) (.field y) := by
  apply PivotBits.TraceCheck.branch
  · apply PivotBits.TraceCheck.seq
    · apply times_right
      · exact times rfl (free rfl) h
      · rfl
      · exact j
    · exact free rfl
  · exact free rfl
  exact free rfl

theorem basis_bound (l : ℕ) {y : ℚ} (h : magnitude y ≤ 2^k) :
    OK k (tree (Scalar.basisCode (K:=ℚ) l).program) (.field y) := by
  apply stream_site
  · exact free rfl
  intro a
  apply PivotBits.TraceCheck.pair
  · exact free rfl
  exact times_right (free rfl) rfl h

theorem radix_bound (l : ℕ) (X : Type) :
    OK k (tree (radixCode (K:=ℚ) (X:=X) l).program) x := free rfl

end WLMI.Setup
