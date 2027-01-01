import FastLDMI.Gate.Replies
import FastLDMI.Audit.Pair24.Replies

/-! # One scalar event or one named procedure evaluation per operand -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 580000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}


open ServiceSteps
open Audit.DemandTrace (request)

abbrev Line (n x y : ℕ) (K : Type) :=
  ChargePairs.Receipt (rows (labels n x y)) (labels n x y) K

/-- A primitive emits its own tag. A named call must return a result.
The time of a line is fixed by its tag and the returned computation. -/
def perform (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (u : Op n x y K) (v : Line n x y K) : Prop :=
  match route u with
  | .inl p => v = .inl p
  | .inr k => ∃ e, reply a test n x y k e ∧ v = .inr (k,e)

def Run (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) (o : List (Line n x y K)) : Prop :=
  List.Forall₂ (perform a test n x y) w o

theorem one {w : List (Op n x y K)} (h : Authentic a test n x y w)
    (u : Op n x y K) (i : u ∈ w) (v : Line n x y K) :
    perform a test n x y u v ↔ v = ChargePairs.attach (method a test n x y) (route u) := by
  unfold perform
  cases g : route u with
  | inl p => exact Iff.rfl
  | inr k =>
    have j : k ∈ invocations w :=
      List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨u,i,g⟩,rfl⟩
    constructor
    · rintro ⟨e,p,rfl⟩
      rw [(agreed h k j e).mp p]
      rfl
    · rintro rfl
      exact ⟨_,(agreed h k j _).mpr rfl,rfl⟩

theorem result {w : List (Op n x y K)} (h : Authentic a test n x y w)
    (v : List (Line n x y K)) :
    Run a test n x y w v ↔ v = ChargePairs.replay a test n x y w := by
  rw [ChargePairs.replay,List.map_map]
  exact pairwise_map (one h) v

end
end FastLDMI.Gate
