import FastLDMI.ReductionAudit.Pair
import FastLDMI.Execution.Operational

/-! # Input-scalar bound on the actual installed execution -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

open Global
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable [Field K] {n x y : ℕ} {z : K → Bool} {J : IntegerInput n x y K}

/-- A diagnostic refinement of the installed code. This uses exactly
the same setup and tape observations. The bound is never evaluated by
the algorithm. -/
def inspected (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : Operational.Record P test n x y) : Prop :=
  letI := test.equality
  let a := Operational.install P K n x y
  l.setup = a.events ∧ annotatedOuter a.pages J s l.tape

theorem inspected_iff (h : IsSkew J) {P : Program} {test : ZeroOracle z}
    (s : LDMI.Result n x y) (l : Operational.Record P test n x y) :
    inspected P test J s l ↔ Operational.run P test J s l := by
  letI := test.equality
  exact and_congr_right fun _ => annotated_iff h s _

end

end FastLDMI.ReductionAudit
