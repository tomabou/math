import FastLDMI.Execution.Wires.Unique
import FastLDMI.Audit.ListingErase.Public
import FastLDMI.Execution.Listing.Equivalence

/-! # Running the service drivers without accounting variables

The raw controller has the same recorded run. Its table computes the
instruction count at each actual operand. Equality of the two installed
tables is only used to identify their occurrence types. -/

open LDMI
namespace FastLDMI.Wires
open Global Global.Concrete Audit.ListingErase
noncomputable section

set_option maxHeartbeats 410000
set_option maxRecDepth 3900
set_option synthInstance.maxSize 2500

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s : LDMI.Result n x y}
    {r : ExecutionLog a test n x y}

def Traces (a : IntegerAlgorithm) (test : ZeroOracle z) (r : ExecutionLog a test n x y)
    (q : Words a test n x y) :=
  letI := test.equality
  Aligned (clockBook a K n x y) r.operations q

theorem traces_iff (q : OperandList a test n x y) :
    OperandRun a test r q ↔ Traces a test r (same a test q) := by
  letI := test.equality
  exact (retype (clockBook_eq a K n x y).symm q r.operations).trans aligned_iff.symm

theorem traces_back (u : Words a test n x y) :
    Traces a test r u ↔ OperandRun a test r (back a test u) := by
  rw [traces_iff,inverse]

/-- The per-entry prices are preserved even when a driver takes many
iterations. The ordered lists are equal, not just their sums. -/
def Driven (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) :=
  letI := test.equality
  (machine a).executes test J s r ∧
  (∃ q, Traces a test r q) ∧
  (∀ q, OperandRun a test r q ↔ Traces a test r (same a test q)) ∧
  ∀ u, Traces a test r u →
    same a test (back a test u) = u ∧
    u.map Listing.Instruction.ticks = (back a test u).map Listing.Instruction.ticks ∧
    Listing.lower u = Listing.lower (back a test u) ∧
    r.cost = Audit.ListingErase.cost a test u ∧ Listing.Invoice r.operations u ∧
    ∃! parts, Partition r.operations u parts

theorem driven (h : Evaluates a test J s r) : Driven a test J s r := by
  letI := test.equality
  obtain ⟨q,g⟩ := h.addressed.1
  refine ⟨h,⟨_,(traces_iff q).mp g⟩,traces_iff,?_⟩
  intro u hu
  have w := (traces_back u).mp hu
  have e := inverse a test u
  have c := charges a test (back a test u)
  rw [e] at c
  have b := w.price.trans (count_eq a test (back a test u))
  rw [e] at b
  have i : Listing.Invoice r.operations u := by
    apply Listing.Executes.invoice (aligned_iff.mp hu)
    rw [c.2.1]
    have t : Instructions a test r (Listing.lower (back a test u)) := Listing.Executes.project w
    exact t.charged
  exact ⟨e,c.1,c.2.1,b,i,Aligned.unique hu i⟩

end
end FastLDMI.Wires
