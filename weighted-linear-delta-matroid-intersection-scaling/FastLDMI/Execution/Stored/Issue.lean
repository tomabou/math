import FastLDMI.Execution.Stored.Raise
import FastLDMI.Execution.Console.Command

/-! # All eleven request programs preserve support -/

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

namespace Honors
open Console (unpack after body)
variable (t : (HeapTree (Entry.Code.width m i) m)) (r y : (Raw.Page m i K)) (c : (Request (Tips m i) (Fin m)))

theorem request (g : SafePage P y) :
    Honors h P Q (after (unpack c).1) (((t,r),(unpack c).2),y) := by
  cases c with
  | watch => apply Honors.watch; exact g
  | batch => apply Honors.batch; exact g
  | raise => apply Honors.raise; exact g
  | _ => exact basic rfl

theorem store {r : Console.Arg m i K Γ Pg} {x : Γ} {y : Pg}
    (d : (Console.put r).Run b x y l) : y = r.val x := by
  obtain ⟨_,u,_⟩ := (Console.put_ok b r x).backward d
  exact u.1

theorem command (g : SafePage P r) :
    Honors h P Q (body (unpack c).1) ((t,r),(unpack c).2) := by
  refine bind (basic rfl) ?_
  intro y u d
  have e : y = r := store d
  rw [e]
  exact request _ _ _ _ g
end Honors

end
end FastLDMI.Saved
