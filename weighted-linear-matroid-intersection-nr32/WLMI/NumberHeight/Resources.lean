import WLMI.ColorHeight.Machinery
import WLMI.ColorHeight.DigitGate
import WLMI.ThreadBits.Implemented

/-! # The digit hierarchy uses the same constants on both kinds of input -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace WLMI.ThreadBits.Digits
open _root_.WLMI.Uniform Scalar Model GateBits History
variable {E : Type} [Field E] [Algebra ℚ E] {d n r i l : ℕ} {c : Uniform.Ticket d} [NeZero d]

theorem Machinery.base (S : MM.Square) (i : ℕ) : Machinery nativeMachine S i := by
  refine ⟨direct,Pull.native,PullFalse.native,Scanning.nativeRunsPair,nativeFitLaws,?_⟩
  intro k
  exact ⟨k,1,Ledger.native k,fee_large ..,pace_pos _⟩

theorem Machinery.third (p : Generator ℚ E c) (S : MM.Square) (A B : Tab ℚ r n)
    (hd : d ≤ 2*l) (hl : l ≤ i) (hb : matrixBits A B ≤ i) :
    Machinery (GateBits.machine p S A B (fits_rate S hd)) S i := by
  let H := GateBits.checks p S A B (fits_rate S hd)
  refine ⟨GateBits.laws ..,Pull.threaded H,PullFalse.threaded H,Scanning.checkedRunsPair H,
    H.fitLaws,?_⟩
  intro k
  refine ⟨_,_,GateBits.ledger p S A B (fits_rate S hd) k,?_,?_⟩
  · unfold GateBits.fee
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · unfold Model.pace Scalar.rate
    gcongr

end WLMI.ThreadBits.Digits
