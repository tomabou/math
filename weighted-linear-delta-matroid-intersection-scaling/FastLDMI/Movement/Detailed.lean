import FastLDMI.Movement.Receipt

/-! # Uniqueness, observation, and the charged length of the refined execution -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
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

structure Detailed (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (r : ExecutionLog a test n x y) : Prop where
  unique : ∃! o : LDMI.Result n x y × List Token, Runs a test J o.1 o.2
  issued : ∃ l, Runs a test J s l
  comparison : ∀ t q, Roster.Executes a test J t q → Receipt a test r q
  guarantee : ∀ t l, Runs a test J t l →
    t = s ∧ (∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ time l ∧ time l ≤ r.cost

theorem detailed (hk : IsSkew J) (e : Evaluates a test J s r) :
    Detailed a test J s r := by
  obtain ⟨q,d⟩ := (Roster.detailed hk e).issued
  have x : Runs a test J s (tokens a test n x y q) := ⟨q,d,rfl⟩
  refine ⟨⟨(s,_),x,?_⟩,⟨_,x⟩,fun _ _ u => receipt e u,?_⟩
  · rintro ⟨t,l⟩ k
    exact Prod.ext (single k x).1 (single k x).2
  rintro t l ⟨p,h,rfl⟩
  have y := receipt e h
  exact ⟨(Roster.information e h).1,y.observed.paid,y.observed.floor,y.count⟩

end
end FastLDMI.Movement
