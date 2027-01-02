import NR53.TraceGridProject
import NR53.ViewShort
import NR53.SwingDates

/-! Connect the three fixed programs with zero-cost product projections. Both dense grid fields are absent throughout. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ}
open Reserve.Panel Reserve.Recall
variable {pl : Scope.Plate F} {π : Plan}

def trimLane (a : LaneInput F) : LaneInput F := (cutConfig a.1,dropGrid a.2.1,a.2.2)
def trimSwing (a : SwingInput F) : SwingInput F := (trimLane a.1,a.2)
abbrev Joint (F : Type) := SwingInput F × Scope.Plate F × ℕ

def exitWires (F : Type) : Code F ((Joint F × Instructions F) × Cursor F) (CarryArg F) :=
  .pair (.seq (.pair (.seq .fst (.pair (.seq .fst .fst) .snd)) .snd) (carryWires F))
    (.seq .fst (.seq .fst .snd))

end NR53.Front.Look
