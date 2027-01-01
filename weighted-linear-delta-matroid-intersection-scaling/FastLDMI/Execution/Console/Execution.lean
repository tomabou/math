import FastLDMI.Execution.Console.Output
import FastLDMI.Execution.Wires.Public

/-! # The deployed controller has a unique output and a unique issued list -/

open LDMI
namespace FastLDMI.Console
open CallTree Global Global.Concrete Audit.ListingErase
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3900
set_option maxHeartbeats 450000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Words a test n x y}

def Executes (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (q : Words a test n x y) : Prop :=
  letI := test.equality
  ∃ f : (machine a).Calls test n x y, (machine a).routed test J s f ∧
    Output (machine a) (clockBook a K n x y) f q

theorem single (u : Executes a test J s q) (v : Executes a test J t l) :
    s = t ∧ q = l := by
  letI := test.equality
  obtain ⟨f,h,g⟩ := u
  obtain ⟨k,d,e⟩ := v
  obtain ⟨rfl,rfl⟩ := Program.routed_single (P:=machine a) (compiled_rigid a) h d
  exact ⟨rfl,output_single g e⟩

theorem forward (e : Evaluates a test J s r) :
    ∃ q, Executes a test J s q ∧ Wires.Traces a test r q := by
  letI := test.equality
  obtain ⟨q,o,h⟩ := output_forward (P:=machine a) (b:=clockBook a K n x y)
    (f:=r.calls) e.2
  exact ⟨q,⟨r.calls,e.1,o⟩,h⟩

theorem backward (e : Executes a test J s q) :
    ∃ r, Evaluates a test J s r ∧ Wires.Traces a test r q := by
  letI := test.equality
  obtain ⟨f,d,o⟩ := e
  obtain ⟨w,h,g⟩ := output_backward o
  exact ⟨⟨f,w⟩,⟨d,h⟩,g⟩

end
end FastLDMI.Console
