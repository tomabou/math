import FastLDMI.ServiceSteps.Responses

/-! # The permanent instruction set for the chosen integer program -/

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

def Runs (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : List (Frame n x y K)) : Prop :=
  ∃ q, Roster.Executes a test J s q ∧ unfoldCalls a test n x y q = l

theorem single {l l' : List (Frame n x y K)}
    (u : Runs a test J s l) (v : Runs a test J t l') : s = t ∧ l = l' := by
  obtain ⟨q,f,rfl⟩ := u
  obtain ⟨q',g,rfl⟩ := v
  obtain ⟨a',b'⟩ := Roster.single f g
  exact ⟨a',congrArg _ b'⟩

structure Issued (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (r : ExecutionLog a test n x y) : Prop where
  unique : ∃! o : LDMI.Result n x y × List (Frame n x y K), Runs a test J o.1 o.2
  produced : ∃ l, Runs a test J s l
  linked : ∀ t q, Roster.Executes a test J t q → Aligned a test r q
  paid : ∀ t l, Runs a test J t l → s = t ∧
    (∀ u ∈ l, 0 < block a test n x y u) ∧ cost a test n x y (trace l) ≤ r.cost

theorem issued (hk : IsSkew J) (e : Evaluates a test J s r) :
    Issued a test J s r := by
  obtain ⟨q,d⟩ := (Roster.detailed hk e).issued
  have x : Runs a test J s (unfoldCalls a test _ _ _ q) := ⟨q,d,rfl⟩
  refine ⟨⟨(s,_),x,?_⟩,⟨_,x⟩,fun _ _ u => aligned e u,?_⟩
  · rintro ⟨t,l⟩ k
    exact Prod.ext (single k x).1 (single k x).2
  rintro t l ⟨p,h,rfl⟩
  have b := aligned e h
  exact ⟨(Roster.single d h).1,b.positive,b.ceiling⟩

end
end FastLDMI.ServiceSteps
