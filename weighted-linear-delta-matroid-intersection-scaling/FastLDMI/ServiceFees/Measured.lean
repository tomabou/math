import FastLDMI.ServiceFees.Flat

/-! # A complete accounting certificate for one flat execution -/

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

structure Measured (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) : Prop where
  size : w.length = (primitives w).length + (invocations w).length
  exact : bill a test n x y w = (primitives w).length + namedBill a test n x y w
  floor : w.length ≤ bill a test n x y w
  positive : ∀ v ∈ w, 0 < fee a test n x y v
  sublist : ∀ v, List.Sublist v w →
    bill a test n x y v + w.length ≤ bill a test n x y w + v.length
  strict : ∀ v, List.Sublist v w → v ≠ w →
    bill a test n x y v < bill a test n x y w

theorem measured (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) : Measured a test n x y w := by
  obtain ⟨e,k⟩ := charges a test n x y w
  exact ⟨e,k,length_le a test w,fun v _ => fee_pos a test n x y v,
    fun _ => sublist_le a test,fun _ => sublist_strict a test⟩

structure Faithful (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (r : ExecutionLog a test n x y)
    (w : List (Op n x y K)) (C ε : ℝ) : Prop
    extends Measured a test n x y w where
  correct : IntegerSpec J s
  expanded : ∀ v ∈ w, lowered v = true
  found : ∃ q, Roster.Executes a test J s q
  costs : ∀ q, Roster.Executes a test J s q →
    (∃! v, Parts a test n x y w ((Movement.tokens a test n x y q).map Token.ticks) v) ∧
      bill a test n x y w + residual a test n x y q = r.cost
  covered : bill a test n x y w ≤ r.cost
  bound : (bill a test n x y w : ℝ) ≤
    C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))

end
end FastLDMI.ServiceSteps
