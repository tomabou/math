import WLMI.PivotBits.TraceOuter
import WLMI.Trials.OneCode

/-! # All nonlinear operands of the concrete deterministic branch -/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
variable {k l r n b : ℕ} {x : V} {a : Twin.Tree}

theorem OK.mono (h : OK k a x) (hk : k ≤ l) : OK l a x :=
  fun e he => (h e he).trans (Nat.pow_le_pow_right (by decide) hk)

theorem certain (p : Input ℚ r n) (v : V) :
    OK (r*(matrixBits p.1 p.2.1+r)) (Twin.code (Uniform.certain ℚ r n)).2
       (.prod (inputValue p) v) := by
  apply seq
  · exact free rfl
  · exact deterministic_trace p

theorem certain_size (D F : Tab ℚ r n) (w : Fin n → ℚ) (v : V) :
    OK ((inputBits D F w)^2) (Twin.code (Uniform.certain ℚ r n)).2
      (.prod (inputValue (D,F,fun i => (w i : ℝ))) v) := by
  apply (certain (D,F,fun i => (w i : ℝ)) v).mono
  change r*(matrixBits D F+r) ≤ _
  unfold inputBits
  rw [sq]
  apply Nat.mul_le_mul <;> omega

end WLMI.PivotBits.TraceCheck
