import FastLDMI.Audit.CallTree.Limit
import FastLDMI.Audit.CallTree.Services
import FastLDMI.Audit.CallTree.Physical

/-! # Every task in a public execution is one of the installed services -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 270000

variable {K : Type} [Field K] [DecidableEq K] {D n x y m i : ℕ} {ε : ℝ}


open CallTree

theorem no_other_tasks (p : Bank m i K) (h : 0 < m) :
    (CallTree.installed h p).Limited (CallTree.Service p) where
  mount _ := trivial
  read _ := trivial
  forest _ := ⟨.harvest,le_rfl⟩
  command x q := machine_permits p x.tree x.raw q

namespace Program

def Authorized (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) : Menu :=
  CallTree.Service (P.selected K n x y)

theorem limits (P : Program) :
    (P.installs K n x y).Limited (P.Authorized K n x y) :=
  no_other_tasks (P.selected K n x y) (shape _ (prepareDims_chosen P.positive n x y)).vertex_pos

variable {z : K → Bool} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {P : Program} {r : P.Transcript test n x y}

omit [DecidableEq K] in
/-- The cost log has no arbitrary task receipts. The number of service
calls is bounded by the number of numerical commands plus the number of
warm starts. This property holds before making a correctness assumption. -/
theorem provenance (u : P.executes test J s r) :
    letI := test.equality
    Within (P.Authorized K n x y) (r.calls.map CallTree.allowance).sum r.events := by
  letI := test.equality
  exact CallTree.Handler.trace_limited P.limits r.calls u.2

omit [DecidableEq K] in
theorem service_only (u : P.executes test J s r)
    {A B : Type} {op : Scaling.Task A B} {x₀ : A} {e : Paid op x₀}
    (entry : Piece.task op x₀ e ∈ r.events) :
    letI := test.equality
    CallTree.Service (P.selected K n x y) op :=
  (provenance u).calls _ entry

end Program

end
end FastLDMI.Global
