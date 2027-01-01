import FastLDMI.Execution.Frame.Bank
import FastLDMI.Audit.CallTree.Physical

/-! # All the action events of a public execution are framed -/

open LDMI
namespace FastLDMI.Global.Program
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

open CallTree Envelope Reduction Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}

/-- This lower bound on work does not require a validity hypothesis on
the input, a bound from the complexity analysis, or an optimality test. -/
theorem framed {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {r : P.Transcript test n x y}
    (u : P.executes test J s r) : Framed r.events := by
  letI := test.equality
  have a : (P.installs K n x y).Funded :=
    installed_funded (P.selected K n x y) (shape _ (prepareDims_chosen P.positive n x y)).vertex_pos
  exact CallTree.Handler.frame a r.calls u.2

end
end FastLDMI.Global.Program

