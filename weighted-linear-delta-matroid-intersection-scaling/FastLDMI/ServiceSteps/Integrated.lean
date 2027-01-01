import FastLDMI.ServiceSteps.Itemization

/-! # Pairing search results with the cost of the same list of operations -/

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

def Performs (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : List (Detail n x y K)) : Prop :=
  ∃ q, Roster.Executes a test J s q ∧ elaborate a test n x y q = l

theorem unique {l l' : List (Detail n x y K)}
    (u : Performs a test J s l) (v : Performs a test J t l') : s = t ∧ l = l' := by
  obtain ⟨q,f,rfl⟩ := u
  obtain ⟨q',g,rfl⟩ := v
  obtain ⟨a',b'⟩ := Roster.single f g
  exact ⟨a',congrArg _ b'⟩

structure Integrated (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (q : Transcript n x y K) : Prop where
  layout : Segments a test r q
  replies : (elaborate a test n x y q).map ResultBlock.answer =
    (Roster.tokens a test n x y q).map Movement.observe
  eliminated : ∀ v ∈ code (elaborate a test n x y q), lowered v = true
  prices : (elaborate a test n x y q).map (unitCost a test n x y) =
    (Movement.tokens a test n x y q).map Token.ticks
  positive : ∀ v ∈ elaborate a test n x y q, 0 < unitCost a test n x y v
  budget : bill a test n x y (code (elaborate a test n x y q)) +
    residual a test n x y q = r.cost

theorem integrated (e : Evaluates a test J s r) (d : Roster.Executes a test J t q) :
    Integrated a test r q := by
  obtain ⟨u,v,c⟩ := fine_all a test n x y q
  have b := aligned e d
  have f := fine_each a test n x y q
  refine ⟨segments e d,u.trans b.responses_eq,v,f.trans (exact_each a test n x y q).2,?_,?_⟩
  · intro w hw
    have h := List.mem_map_of_mem (f:=unitCost a test n x y) hw
    rw [f] at h
    obtain ⟨g,hg,u⟩ := List.mem_map.mp h
    exact (b.positive g hg).trans_eq u
  rw [c,books]
  exact (Roster.information e d).2.1.symm

end
end FastLDMI.ServiceSteps
