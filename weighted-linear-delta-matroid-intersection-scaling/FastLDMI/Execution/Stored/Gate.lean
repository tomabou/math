import FastLDMI.Execution.Stored.Arguments

/-! # Checking cache arguments at gate dispatch -/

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

def Pass (P : Cargo Rows Cols K → Prop) :
    {A B : Type} → Console.Gate m i K Γ A B → A → Prop
  | _,_,.watch _,v | _,_,.batch _,v => P v.2.2
  | _,_,_,_ => True

def simpleGate : {A B : Type} → Console.Gate m i K Γ A B → Bool
  | _,_,.watch _ | _,_,.batch _ => false
  | _,_,_ => true

theorem Pass.simple {g : Console.Gate m i K Γ A B} (e : simpleGate g = true) (v : A) :
    Pass P g v := by
  cases g <;> first | exact True.intro | cases e

theorem Stable.gate (a : Stable b P Q) (h : Matches b f) {g : Console.Gate m i K Γ A B}
    {x : Γ} {v : A} {y : B}
    (e : Pass P g v) (r : (Console.resolve b g x).Fire v y l) :
    Covered h P Q l := by
  cases g with
  | harvest => exact Stable.fire a h .harvest e r
  | rebuild => exact Stable.fire a h .rebuild e r
  | watch w => exact Stable.fire a h (.watch (w.val x)) e r
  | batch w => exact Stable.fire a h (.batch (w.val x)) e r
  | prepare w => exact Stable.fire a h (.prepare (w.val x)) e r
  | sizes => exact Stable.fire a h .sizes e r
  | individual => exact Stable.fire a h .individual e r
  | trial w => exact Stable.fire a h (.trial (w.val x)) e r
  | advance => exact Stable.fire a h .advance e r
  | high => exact Stable.fire a h .high e r
  | low w => exact Stable.fire a h (.low (w.val x)) e r

end
end FastLDMI.Saved
