import FastLDMI.Execution.Subcall.Operational
import FastLDMI.Execution.Subcall.PaidTokens
import FastLDMI.Execution.Boundary.Installed

/-! # Pointwise charging for every instruction of the installed program -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ} {a : IntegerAlgorithm}
    {test : ZeroOracle z} {r : ExecutionLog a test n x y} {l : List Subcalls.Token}

theorem Instructions.charged (v : Instructions a test r l) : Subcalls.Charged l := by
  letI := test.equality
  exact Subcalls.Realize.charged v
    (Subcalls.Book.compiled_funded a K n x y) (Boundary.compiled_productive a K n x y)

theorem Instructions.each_step (v : Instructions a test r l) :
    r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l ∧
    (∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ r.cost :=
  ⟨v.cost.2,v.charged,v.charged.length_le.trans_eq v.cost.1.symm⟩

end
end FastLDMI
