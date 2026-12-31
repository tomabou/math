import NR53.TraceGridKit
import NR53.ViewCopy
import NR53.ViewRead

/-! Load tops and plate handles and return a bounded pocket of scalar arrays. Reading or copying those arrays is charged at unit cost. -/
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

abbrev GridScene (F : Type) := SceneArg (BatchArg F)

def openFrame (x : GridScene F) : WorkArg F := (x.1.1,fun _ _ _ => 0)
def takePlate (x : GridScene F) := x.1.1.1.1.2.1.1
def readFrame (x : GridScene F) : Joint F :=
  (expandStep (openFrame x),takePlate x,x.1.2)

end NR53.Front.Look
