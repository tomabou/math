import WLMI.SetupHeight.GateBudget
import WLMI.SetupHeight.GateRuntime
import WLMI.SetupHeight.ThreadChecks

/-! # A concrete threaded machine for every rational companion ticket -/
noncomputable section
namespace WLMI.GateBits
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height WLMI.FieldHeight
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck
open WLMI.Uniform WLMI.Uniform.Rational WLMI.Scalar WLMI.ThreadBits
variable {n r d U k l : ℕ} {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E]
    [NeZero d] (p : Generator ℚ E c) (Q : MM.Square)
    (A B : Tab ℚ r n)

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def checks (hu : fits Q d U) : Checks (runtime p Q hu) where
  gauge := arrayGauge (Source A B) p
  fee := fee Q d (matrixBits A B)
  monotone := fee_mono _ _ _
  short k := Bounded d ((matrixBits A B+1)*expanded d k)
  bound := bounded_source p A B
  invert := by
    intro k x hx
    obtain ⟨h₁,h₂,h₃⟩ := fee_covers Q d (matrixBits A B) k
    exact reciprocal Q (NeZero.pos d) c hx h₁ h₂ h₃
  multiply := by
    intro k x hx
    obtain ⟨h₁,h₂,_⟩ := fee_covers Q d (matrixBits A B) k
    exact product c hx h₁ h₂

abbrev machine (hu : fits Q d U) := (checks p Q A B hu).machine

theorem actual (hu : fits Q d U) {X Y : Type} (cmd : Cmd (FieldVec p.b) X Y) (x : V) :
    (machine p Q A B hu).safe k (tree cmd) x ↔
    OK (fee Q d (matrixBits A B) k)
      (tree (Cmd.thread (L:=FieldVec p.b) (dynamic (engine Q (NeZero.pos d))) U cmd))
      (.prod (matrix (WLMI.Uniform.companion ℚ c)) x) :=
  (checks p Q A B hu).actual cmd x

theorem fits_rate (hh : d ≤ 2*l) : fits Q d (Scalar.rate Q l) := by
  change 2000*(d+1)^6+Rapid.reduction Q d < Scalar.rate Q l
  have h := Scalar.allowance Q (NeZero.pos d) hh
  have hp := NeZero.pos d
  have hl : 0 < l := by omega
  ring_nf at h ⊢
  omega

end WLMI.GateBits
end
