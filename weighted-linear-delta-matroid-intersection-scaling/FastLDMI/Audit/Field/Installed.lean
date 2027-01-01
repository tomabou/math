import FastLDMI.Audit.Field.Boundary
import FastLDMI.Envelope.Assembly

/-! Connect the one-argument field tests to the actual reduction
installed behind the public page controller. The signed machine
and its initialization are unchanged. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical Envelope

set_option synthInstance.maxSize 2200
set_option maxHeartbeats 400000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}

def directly (P : Family) (h : ZeroOracle z)
    (J : IntegerInput n x y K) (r : LDMI.Result n x y) (t : ℕ) : Prop :=
  letI := h.equality
  let p := P K n x y
  outer h (reserved (n := n) (x := x) (y := y)
    (p.storage.entries p.height) p.engine p.multiplier p.small) J r t

theorem directly_iff (P : Family) (h : ZeroOracle z)
    (J : IntegerInput n x y K) (r : LDMI.Result n x y) (t : ℕ) :
    directly P h J r t ↔ P.Exec h J r t := by
  letI := h.equality
  let p := P K n x y
  exact outer_exact h (reserved (n := n) (x := x) (y := y)
    (p.storage.entries p.height) p.engine p.multiplier p.small) J r t

end FastLDMI.Audit.FieldCheck
