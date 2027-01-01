import FastLDMI.ServiceSteps.Omissions
import FastLDMI.ServiceSteps.Shape

/-! # An additive certificate even for individual service calls -/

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

theorem balance_refined {b c : List Token} (h : List.Forall₂ Movement.Refines b c) :
    Movement.time b + Movement.difference b c = Movement.time c := by
  induction h with
  | nil => rfl
  | @cons i j l u d _ ih =>
    have k := d.cost
    change i.ticks + Movement.time l +
      (j.ticks-i.ticks + Movement.difference l u) = j.ticks + Movement.time u
    omega

def residual (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (q : Transcript n x y K) :=
  Movement.difference (Movement.tokens a test n x y q) (Roster.tokens a test n x y q)

theorem books (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (q : Transcript n x y K) :
    cost a test n x y (trace (unfoldCalls a test n x y q)) + residual a test n x y q =
      Roster.elapsed a test n x y q := by
  rw [exact_sum,residual,balance_refined (Movement.refines a test q),Movement.original]

def certified (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (j : CallTree.Job) (q : Transcript n x y K) : Prop :=
  letI := test.equality
  (∃! z, Roster.Complete ((machine a).selected K n x y).power z q ∧
    Shape z (markers (trace (unfoldCalls a test n x y q)))) ∧
  cost a test n x y (trace (unfoldCalls a test n x y q)) + residual a test n x y q =
    j.ticks

theorem certifies (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (j : CallTree.Job) (q : Transcript n x y K)
    (d : letI := test.equality
         Corresponds ((machine a).selected K n x y) (Roster.action a K n x y)
            (.service j) q) : certified a test n x y j q := by
  letI := test.equality
  obtain ⟨⟨u,g,h⟩,p⟩ := d
  refine ⟨⟨u,⟨g,complete _ _ g⟩,fun z e => h z e.1⟩,?_⟩
  rw [books,p]
  exact Roster.total_of_owned _ _ q g.1

end
end FastLDMI.ServiceSteps
