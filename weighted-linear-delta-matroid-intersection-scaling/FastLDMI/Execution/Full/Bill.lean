import FastLDMI.Execution.Boundary.Operational
import FastLDMI.Execution.Full.Base
import FastLDMI.ScalarAudit
import FastLDMI.Execution.Frame.Program
import FastLDMI.Execution.Frame.Positive
import FastLDMI.Execution.Full.Surface
import FastLDMI.ReductionAudit.Inspection

/-! # The cost of the expanded listing and signed operation guarantees -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 290000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s u : LDMI.Result n x y}
    {r q : P.Transcript test n x y}

open CallTree Envelope Reduction.Physical Scaling.ScalarBound

/-- These conditions concern the values, addresses and setup events in
the actual outer trace. -/
structure Operational.Safe (J : IntegerInput n x y K) (l : Record P test n x y) : Prop where
  overhead : 4 ≤ l.setup.length ∧
    l.setup.length ≤ Global.overhead P.degree * inputSize n x y
  operands : protects (envelope (inputSize n x y) (maxWeight J)) l.tape
  division : ∀ b, Whole.Event.scaling (.unit (.half b)) ∈ l.tape →
    0 < b ∧ b = b/2+b/2

/-- These guarantees are derived from an execution. In particular,
the action interpreter does not consult the ledger or the bounds. -/
structure Global.Program.Transcript.Accounted (J : IntegerInput n x y K)
    (r : P.Transcript test n x y) : Prop where
  exactOuter : r.cost = (erase r).cost
  exactInner : r.cost = r.clock
  items : r.Itemized
  expansion : r.Expanded
  frames : Framed r.operations
  each : ∀ e ∈ r.operations, 0 < e.ticks
  length : r.operations.length + 3 * (jobs r.operations).length ≤ r.cost
  paid : r.operations.length + 2 * (jobs r.operations).length + jobTotal r.operations ≤ r.cost
  partition : r.operations.length = (units r.operations).length +
    (pulses r.operations).length + (jobs r.operations).length
  charge : r.cost = (units r.operations).length + paymentTotal r.operations +
    jobTotal r.operations
  sequence : outline r.operations = (erase r).tape.flatMap summary
  digit : ∀ o, Piece.digit o ∈ r.operations →
    permits (labels n x y) (envelope (inputSize n x y) (maxWeight J)) o
  exactHalf : ∀ b, Piece.digit (.half b) ∈ r.operations → 0 < b ∧ b = b/2+b/2
  positive : 4 ≤ r.cost
  scalars : Safe J (erase r)
  reduction : ∀ u, P.executes test J u r → ReductionAudit.inspected P test J u (erase r)

theorem Operational.accounted (d : P.Stable) (c : ServiceTime.Certified P)
    (a : Boundary.Productive P)
    (skew : IsSkew J) (e : P.executes test J s r)
    (h : Safe J (erase r)) : r.Accounted J := by
  have f : Framed r.operations :=
    (Framed.steps (erase r).setup).append (Program.framed e)
  have j : ∀ a ∈ jobs r.operations, 0 < a.ticks := by
    rw [Program.Transcript.operations,stream,skip_steps]
    exact c.job_positive e
  refine ⟨same_cost d e,same_duration d e,(recorded d e).itemized,expanded a e j,
    f,f.individual j,f.length_bound j,f.lower,
    CallTree.partition _,CallTree.ledger _,surface e,
    fun _ z => digit_permitted (surface e) h.operands z,
    fun b z => h.division b (half_origin (surface e) z),?_,h,
    fun u w => (ReductionAudit.inspected_iff skew u _).mpr (recorded d w).base⟩
  rw [same_cost d e,Operational.Transcript.cost]
  exact h.overhead.1.trans (Nat.le_add_right _ _)

end
end FastLDMI
