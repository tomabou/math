import FastLDMI.Execution.Boundary.Funded
import FastLDMI.Execution.Boundary.Installed
import FastLDMI.Execution.Full.Record
import FastLDMI.Audit.CallTree.Itemized

/-! # Operand-level expansion for every controller execution -/

open LDMI
namespace FastLDMI
open Global Operational CallTree
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {r : P.Transcript test n x y}

def Global.Program.Transcript.Expanded (r : P.Transcript test n x y) : Prop :=
  letI := test.equality
  Boundary.Funded (P.selected K n x y) r.operations

theorem Operational.expanded (a : Boundary.Productive P)
    (e : P.executes test J s r) (b : ∀ j ∈ jobs r.operations, 0 < j.ticks) : r.Expanded := by
  letI := test.equality
  have h := Boundary.certify (Program.origin e) (Program.provenance e).calls (erase r).setup
  exact Boundary.fund (a K n x y) h b

end
end FastLDMI
