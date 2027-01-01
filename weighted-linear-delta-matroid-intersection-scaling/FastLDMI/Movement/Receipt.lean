import FastLDMI.Movement.Original

/-! # The same data and control flow in a complete execution -/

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

structure Receipt (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (q : Transcript n x y K) : Prop where
  original : Instructions a test r (Roster.tokens a test n x y q)
  every : List.Forall₂ Refines (tokens a test n x y q) (Roster.tokens a test n x y q)
  observed : TranscriptBound (tokens a test n x y q) (Roster.tokens a test n x y q)
  count : time (tokens a test n x y q) ≤ r.cost
  difference_eq : time (tokens a test n x y q) +
    difference (tokens a test n x y q) (Roster.tokens a test n x y q) = r.cost

theorem receipt (e : Evaluates a test J s r) (d : Roster.Executes a test J t q) :
    Receipt a test r q := by
  have h := refines a test q
  have f := refine_stream h (original_pos e d)
  have k : time (Roster.tokens a test n x y q) = r.cost :=
    (original a test q).trans (Roster.information e d).2.1.symm
  exact ⟨Roster.instructions e d,h,f,f.ceiling.trans_eq k,f.exact.trans k⟩

/-- This is the replacement at the level of actual issued operations.
The trace is an output of the interpreter on the fixed program. -/
def Runs (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : List Token) : Prop :=
  ∃ q, Roster.Executes a test J s q ∧ tokens a test n x y q = l

theorem single {l l' : List Token} (u : Runs a test J s l) (v : Runs a test J t l') :
    s = t ∧ l = l' := by
  obtain ⟨q,f,rfl⟩ := u
  obtain ⟨q',g,rfl⟩ := v
  obtain ⟨a',b'⟩ := Roster.single f g
  exact ⟨a',congrArg _ b'⟩

end
end FastLDMI.Movement
