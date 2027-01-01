import FastLDMI.Execution.Subcall.Certificate
import FastLDMI.Execution.Boundary.Operational

/-! # Installing the same service programs at all input dimensions -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 330000

namespace Subcalls

abbrev Tables (P : Program) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ), Book (P.selected K n x y)

def tables (a : IntegerAlgorithm) : Tables (compiled a) :=
  fun K _ _ n x y => Book.compiledBook a K n x y

end Subcalls

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {P : Program} {test : ZeroOracle z} {r : P.Transcript test n x y}

def Global.Program.Transcript.Detailed (r : P.Transcript test n x y) : Prop :=
  letI := test.equality
  Subcalls.Certified (P.selected K n x y) r.operations

theorem Operational.subcall_detail (t : Subcalls.Tables P) (e : r.Expanded) : r.Detailed := by
  letI := test.equality
  exact Subcalls.certify (t K n x y) e.toCertified

/-- The actual, fixed translations run using inputs held by the
controller. The token sequence has no charge fields for service calls. -/
def Instructions (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (l : List Subcalls.Token) : Prop :=
  letI := test.equality
  Subcalls.Realize (Subcalls.tables a K n x y) r.operations l

theorem instructions_exist (a : IntegerAlgorithm) (test : ZeroOracle z)
    {r : ExecutionLog a test n x y} (u : r.Detailed) :
    ∃ l, Instructions a test r l := by
  letI := test.equality
  exact u.available (Subcalls.tables a K n x y)

theorem Instructions.cost {a : IntegerAlgorithm} {r : ExecutionLog a test n x y}
    {l : List Subcalls.Token} (v : Instructions a test r l) :
    r.cost = Subcalls.clock l ∧
    r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l := by
  letI := test.equality
  have h := Subcalls.Realize.bill v
  exact ⟨h.time,h.formula⟩

end
end FastLDMI
