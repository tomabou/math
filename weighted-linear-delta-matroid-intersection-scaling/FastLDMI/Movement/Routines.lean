import FastLDMI.Movement.Lift
import FastLDMI.ClosedCapsule.Motion
import FastLDMI.Global.Grid.Doubled

/-! # Closed arguments of the three non-scalar procedures -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]
open Arbor Polar Motion
open Evaluation
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]
open Distance Numeric
variable [DecidableEq V]

/-- The three permitted calls in these two motion procedures. The width
is represented by its predecessor, computed in the square-root loop. -/
inductive Routine (V T W K : Type) : Type → Type 1
  | short : Axis V → MM.Bank → ℕ → (V → V) → (V → Option V) → Finset V →
      Finset V → ℤ → ℕ → Store V K → Routine V T W K (ClosedCapsule.Output V K)
  | long : Axis V → MM.Bank → ℕ → (V → V) → (V → Option V) → Finset V →
      Finset V → ℤ → ℤ → Store V K → Routine V T W K (ClosedCapsule.Output V K)
  | grid : Axis W → Axis V → Tree T W → T → (W → ℕ) → MatrixD V W →
      Routine V T W K (MatrixD V W)

def perform : {A : Type} → Routine V T W K A → MM.Result A
  | _,.short v β j mate owner F t c d x =>
    ClosedCapsule.short v (v.sum v) β (Nat.succ_pos j) mate owner F t c d x
  | _,.long v β j mate owner F t c u x =>
    ClosedCapsule.long v (v.sum v) β (Nat.succ_pos j) mate owner F t c u x
  | _,.grid a v B seed δ D =>
    let z := Global.Sweep.doubled a v B seed δ D
    ⟨z.val,z.time⟩

/-- No numeric charge in either kind of entry. -/
inductive Item (V T W K : Type) : Type 1
  | step : Steps.Event → Item V T W K
  | call {A : Type} : Routine V T W K A → Item V T W K

def ticks : Item V T W K → ℕ
  | .step _ => 1
  | .call p => (perform p).cost

abbrev Path (V T W K : Type) := List (Item V T W K)

def units (l : Path V T W K) : ℕ := (l.map ticks).sum

def basic (e : List Steps.Event) : Path V T W K := e.map .step

theorem units_append (l r : Path V T W K) :
    units (l ++ r) = units l + units r := by
  simp [units]

theorem units_basic (e : List Steps.Event) :
    units (basic e : Path V T W K) = e.length := by
  induction e with
  | nil => rfl
  | cons i l ih =>
    change 1 + units (basic l : Path V T W K) = _
    rw [ih,List.length_cons,Nat.add_comm]

theorem units_call (p : Routine V T W K A) :
    units [Item.call p] = (perform p).cost := Nat.add_zero _

end
end FastLDMI.Movement
