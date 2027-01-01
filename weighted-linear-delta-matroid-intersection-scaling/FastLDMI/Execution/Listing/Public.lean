import FastLDMI.Execution.Listing.Invoice

/-! # Typed instruction lists for the installed algorithm -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3900
set_option maxHeartbeats 360000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ} {a : IntegerAlgorithm}
    {test : ZeroOracle z} {r : ExecutionLog a test n x y} {l : List Subcalls.Token}

/-- A list of instructions and operands in the fixed program. -/
abbrev OperandList (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :=
  letI := test.equality
  Listing.ProgramList (Subcalls.tables a K n x y)

def OperandRun (a : IntegerAlgorithm) (test : ZeroOracle z) (r : ExecutionLog a test n x y)
    (q : OperandList a test n x y) : Prop :=
  letI := test.equality
  Listing.Executes (Subcalls.tables a K n x y) r.operations q

def OperandTrace (a : IntegerAlgorithm) (test : ZeroOracle z) (r : ExecutionLog a test n x y)
    (l : List Subcalls.Token) : Prop :=
  letI := test.equality
  ∃ q : OperandList a test n x y, OperandRun a test r q ∧ Listing.lower q = l

theorem instructions_iff_operands :
    Instructions a test r l ↔ OperandTrace a test r l := by
  letI := test.equality
  exact Listing.projection

theorem OperandRun.invoice {q : OperandList a test n x y} (d : OperandRun a test r q) :
    letI := test.equality
    Listing.Invoice r.operations q := by
  letI := test.equality
  have u : Instructions a test r (Listing.lower q) := Listing.Executes.project d
  exact Listing.Executes.invoice d u.charged

/-- Both directions of reconstruction and pointwise agreement. -/
def Addressed (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) : Prop :=
  letI := test.equality
  (∃ q, OperandRun a test r q) ∧
  (∀ l, Instructions a test r l ↔ OperandTrace a test r l) ∧
  ∀ q : OperandList a test n x y, OperandRun a test r q →
    r.cost = (q.map Listing.Instruction.ticks).sum ∧ Listing.Invoice r.operations q

theorem address (d : r.Detailed) : Addressed a test r := by
  letI := test.equality
  obtain ⟨l,e⟩ := instructions_exist a test d
  obtain ⟨q,h,_⟩ := instructions_iff_operands.mp e
  exact ⟨⟨q,h⟩,fun _ => instructions_iff_operands,fun _ f => ⟨f.invoice.total,f.invoice⟩⟩

end
end FastLDMI
