import FastLDMI.Execution.Stored.Honors

/-! # Routines requiring no stored cache as an input -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {K : Type} {m i : ℕ}
variable [Field K]
open Global.Cache Roster
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

variable [DecidableEq K] {p : Bank m i K} {b : Book p} {f : Roster.Action m i K}

variable {Γ Δ Θ A B C : Type} {h : Matches b f} {l k : Listing.ProgramList b}
open Boundary (Script Tape)
local notation "Rows" => Tips m i
local notation "Cols" => Fin i
local notation "MemT" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Req" => Request Rows (Fin m)

def simpleRoutine : {Γ A : Type} → Console.Routine m i K Γ A → Bool
  | _,_,.compute a | _,_,.arithmetic _ a => plain a.program
  | _,_,.service g a => simpleGate g && plain a.program
  | _,_,.bind r s | _,_,.choose _ r s => simpleRoutine r && simpleRoutine s
  | _,_,.decode _ r => simpleRoutine r

theorem Honors.basic {a : Console.Routine m i K Γ A} {x : Γ}
    (e : simpleRoutine a = true) : Honors h P Q a x := by
  induction a with
  | compute => exact compute (Allowed.basic e)
  | arithmetic => exact arithmetic (Allowed.basic e)
  | service g r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
    exact service (Allowed.basic v) (fun w _ _ => Pass.simple u w)
  | bind r s u v =>
    obtain ⟨d,k⟩ := Bool.and_eq_true_iff.mp e
    exact bind (u d) (fun _ _ _ => v k)
  | choose g r s u v =>
    obtain ⟨d,k⟩ := Bool.and_eq_true_iff.mp e
    exact choose (u d) (v k)
  | decode g r u => exact decode (fun _ _ => u e)

end
end FastLDMI.Saved
