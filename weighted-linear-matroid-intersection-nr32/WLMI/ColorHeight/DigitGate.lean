import WLMI.ColorHeight.DigitLedger

/-! # The companion implementation contains no real leaves in field data -/
noncomputable section
namespace WLMI.GateBits
open History BodyHeight Model Height FieldHeight
open WLMI.Uniform WLMI.Uniform.Rational Scalar ThreadBits
variable {n r d U k : ℕ} {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E]
    [NeZero d] (p : Generator ℚ E c) (Q : MM.Square)
    (A B : Tab ℚ r n)
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem ledger (hu : fits Q d U) (k : ℕ) :
    Ledger (machine p Q A B hu) k (fee Q d (matrixBits A B) k) (pace U) := by
  apply Ledger.threaded (checks p Q A B hu)
  · intro D b x
    change RealLeaves _ _ (.array fun i : Fin d => Twin.includeScalar ℚ ℚ (x i))
    simp only [Twin.includeScalar_self]
    exact .array fun _ => .field
  · intro D b
    change RealLeaves _ _ (.array fun i : Fin d => .array fun j : Fin d =>
      Twin.includeScalar ℚ ℚ (companion ℚ c i j))
    simp only [Twin.includeScalar_self]
    exact .array fun _ => .array fun _ => .field

end WLMI.GateBits
