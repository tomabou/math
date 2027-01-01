import FastLDMI.Gate.Transfer
import FastLDMI.LiveTables

/-! # Weighted linear delta-matroid intersection in the unit-cost model -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 290000

/-- Deterministic integer-weight linear delta-matroid intersection.

One finite choice of parameters per ε, for all fields with a zero
test and all public and private dimensions. The same parameters
support scalar implementations of matrix products, elimination
and pivots, including table conversion in both search routines.
There is a unique output and finite execution record. For that
output the selected routines issue a unique list of instructions.
The four reductions admit an integer execution at the same cost.
The service drivers compute the output and emit the operands of the instructions
in one run. They preserve the exact charge of each block. Erasing
the additional annotations gives exactly the timed pseudocode. The same value and cost are obtained
from instructions carrying only operands and service identifiers.
The service alphabet depends only on the dimensions and field.
The ordered operations of every request, its control charges,
and its position in the sequence of all service calls are certified.
Every issued transcript has a finite presentation using saved cell data.
The dimensions fix the width of the arrays that index these cells.
Each presentation is faithfully represented by a finite tree of tags,
field elements and integers. Each position has a unique price. Every
cut has a unique cost split, and omitting any charge lowers the sum.
Every instruction contributes at least one unit. An interval computed from N, W, C and ε
alone covers the prices recorded before and after the numerical
commands. The refinement evaluates the array and control programs in the
trial and price updates. It preserves every observation, with the same
uniform bound on the resulting charges. Both search phases are
expanded on their original arguments. Their output and instruction
prices are derived together. Every proper sublist of the resulting
frames costs strictly less, as does every proper sublist of the flat
code. Each scalar instruction costs one. The remaining charges are the
prices returned by the named procedures on their actual operands.
Each root search and each of the queries in its preparation
admits a finite execution with the actual arguments. Requiring
this evidence in the dispatcher gives a unique ordered sequence
of replies and recovers the same bill. Independent observations
of the scalar data, price list, motion and expanded opcodes are
aligned at every position of the run. The same fixed tables support the joint
stack and pivot interpreter. Every run satisfies the specification, accounting
invariants and pointwise bound. -/
theorem weighted_linear_delta_matroid_intersection (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Audit.LiveTables.Installed a.val ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      (∀ s t, Executes a test J s t ↔
        ∃ q, Operates a test J s q ∧ t = operationCount a test q) ∧
      (∃! o : LDMI.Result n x y × List ℕ,
        ∃ d : Saved.Script n x y K, Saved.Runs a test J o.1 d ∧
          o.2 = d.map (Saved.price a test n x y)) ∧
      (∀ s d, Saved.Runs a test J s d →
        IntegerSpec J s ∧ (∀ v ∈ d, 0 < Saved.price a test n x y v) ∧
        (((d.map (Saved.price a test n x y)).sum : ℕ) : ℝ) ≤
          C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ))) ∧
      (∀ s r, Evaluates a test J s r →
        Audit.Mass.fixed J r (Audit.Mass.allowance C ε (n+x+y+1) (maxWeight J)) ∧
        Movement.Bounded a test J s r C ε ∧
        Gate.Guaranteed a test J s r C ε ∧
        Recording.Detailed a test J s r ∧ Saved.Evidence a test J s r ∧ Roster.Ledger a test J s r ∧
        Console.Detailed a test J s r ∧ Wires.Driven a test J s r ∧ Addressed a test r ∧ r.Detailed ∧
        (∃ l, Instructions a test r l) ∧
        ∀ l, Instructions a test r l →
          r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l ∧
          (∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ r.cost) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧
        (r.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,hC,v,g⟩ := CheckedTables.choose hε
  exact ⟨a,C,hC,Audit.LiveTables.installed v,Gate.transfer g⟩

end
end FastLDMI
