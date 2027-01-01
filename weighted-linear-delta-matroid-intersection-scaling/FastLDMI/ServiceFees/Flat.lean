import FastLDMI.ServiceFees.Separate
import FastLDMI.ServiceFees.Cuts

/-! # Flat execution and the exact contribution of the two kinds of instruction -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Transcript n x y K}

abbrev RoutineName (n x y : ℕ) (K : Type) := Named (rows (labels n x y)) (labels n x y) K

def method (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (k : RoutineName n x y K) : Evaluation :=
  letI := test.equality
  runNamed ((machine a).selected K n x y) (install a.property K n x y) k

def namedBill (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (l : List (Op n x y K)) :=
  ((invocations l).map (fun k => (method a test n x y k).2.cost)).sum

theorem charges (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (l : List (Op n x y K)) :
    l.length = (primitives l).length + (invocations l).length ∧
    bill a test n x y l = (primitives l).length + namedBill a test n x y l := by
  letI := test.equality
  exact split_fine ((machine a).selected K n x y) (install a.property K n x y) l

theorem method_pos (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (k : RoutineName n x y K) : 0 < (method a test n x y k).2.cost := by
  letI := test.equality
  exact named_positive (Boundary.compiled_productive a K n x y) (install a.property K n x y) k

/-- Flat operation stream, without an externally supplied answer or bill. -/
def Emits (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (w : List (Op n x y K)) : Prop :=
  ∃ l, Performs a test J s l ∧ code l = w

theorem single_flat {v w : List (Op n x y K)}
    (u : Emits a test J s v) (u' : Emits a test J t w) : s = t ∧ v = w := by
  obtain ⟨l,h,rfl⟩ := u
  obtain ⟨l',g,rfl⟩ := u'
  exact ⟨(unique h g).1,congrArg _ (unique h g).2⟩

end
end FastLDMI.ServiceSteps
