import FastLDMI.Movement.Chosen

/-! # The reference charge is the sum on the original instructions -/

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

theorem original (a : IntegerAlgorithm) (test : ZeroOracle z) (q : Transcript n x y K) :
    time (Roster.tokens a test n x y q) = Roster.elapsed a test n x y q := by
  letI := test.equality
  simp only [time,Roster.tokens,List.map_map,Roster.elapsed,Roster.charge]
  have e : Token.ticks ∘ Roster.read ((machine a).selected K n x y) (Roster.action a K n x y)
      = Roster.fee ((machine a).selected K n x y) (Roster.action a K n x y) :=
    funext (Roster.price _ _)
  rw [e]

theorem original_pos (e : Evaluates a test J s r) (d : Roster.Executes a test J t q) :
    ∀ u ∈ Roster.tokens a test n x y q, 0 < u.ticks := by
  letI := test.equality
  intro u p
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp p
  rw [Roster.price]
  exact (Roster.information e d).2.2.2.1 w h

end
end FastLDMI.Movement
