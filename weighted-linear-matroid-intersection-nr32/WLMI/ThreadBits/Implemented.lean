import WLMI.ThreadBits.ControlLaws

/-! # The parameterized execution satisfies every control-flow rule -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight PivotBits.TraceCheck
open Twin (Value Instruction)
variable {K : Type} [Field K] [DecidableEq K]

theorem Checks.laws {R : Runtime K} (H : Checks R) (hf : ∀ k, k ≤ H.fee k) :
    Laws H.machine where
  run := R.result_run
  numeric := by
    intro k o x ho hx
    apply safe_atom
    rw [R.plain_atom o ho]
    apply seq (free rfl)
    rw [out_atom]
    exact atom (hx.trans (Nat.pow_le_pow_right (by decide) (hf k)))
  alarm := by
    intro k a x ha t
    exact delay_ok (Setup.safe_alarm (delay_ok ha 2) _) _
  branch := choose_safe
  option := opt_safe
  sum := sum_safe
  repeatUntil := loop_safe
  fold := indexed_safe
  stream := emit_safe
  unwind := stack_safe

end WLMI.ThreadBits

namespace WLMI.GateBits
open ThreadBits History WLMI.Uniform
variable {r n d U : ℕ} {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E] [NeZero d]

theorem fee_large (Q : MM.Square) (d b k : ℕ) : k ≤ fee Q d b k :=
  (show k ≤ 1+d+b+k by omega).trans
    ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by unfold scale; omega)))

theorem laws (p : Generator ℚ E c) (Q : MM.Square) (A B : Tab ℚ r n) (hu : fits Q d U) :
    Laws (machine p Q A B hu) :=
  (checks p Q A B hu).laws (fee_large Q d (matrixBits A B))

end WLMI.GateBits
