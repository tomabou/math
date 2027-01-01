import FastLDMI.Execution.Listing.Public
import FastLDMI.Execution.Full.Erasure

/-! # Eliminating every service time from the trace at the public interface -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3900
set_option maxHeartbeats 360000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ} {a : IntegerAlgorithm}
    {test : ZeroOracle z} {r : ExecutionLog a test n x y} {l : List Subcalls.Token}

variable {J : IntegerInput n x y K} {s : LDMI.Result n x y}

theorem Evaluates.addressed (d : Evaluates a test J s r) : Addressed a test r := by
  have f : ∀ j ∈ CallTree.jobs r.operations, 0 < j.ticks := by
    rw [Program.Transcript.operations,stream,CallTree.skip_steps]
    exact (ServiceTime.compiled_certified a).job_positive d
  exact address (subcall_detail (Subcalls.tables a)
    (expanded (Boundary.compiled_productive a) d f))

/-- The instruction list contains just operands and unit commands. -/
def Operates (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (q : OperandList a test n x y) : Prop :=
  ∃ r, Evaluates a test J s r ∧ OperandRun a test r q

def operationCount (a : IntegerAlgorithm) (test : ZeroOracle z)
    (q : OperandList a test n x y) : ℕ :=
  letI := test.equality
  (q.map Listing.Instruction.ticks).sum

theorem OperandRun.price {q : OperandList a test n x y} (h : OperandRun a test r q) :
    r.cost = operationCount a test q := by
  letI := test.equality
  exact h.invoice.total

theorem executes_iff_operates (a : IntegerAlgorithm) (test : ZeroOracle z)
    (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    Executes a test J s t ↔
      ∃ q, Operates a test J s q ∧ t = operationCount a test q := by
  rw [executes_iff_evaluates a test h]
  constructor
  · rintro ⟨r,d,e⟩
    obtain ⟨q,u⟩ := d.addressed.1
    exact ⟨q,⟨r,d,u⟩,e.trans u.price⟩
  · rintro ⟨q,⟨r,d,u⟩,e⟩
    exact ⟨r,d,e.trans u.price.symm⟩

end
end FastLDMI
