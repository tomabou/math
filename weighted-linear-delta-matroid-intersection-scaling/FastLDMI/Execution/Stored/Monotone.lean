import FastLDMI.Execution.Stored.Chain

/-! # Transporting support along a representation theorem -/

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

theorem line_imp {R : Cargo Rows Cols K → Prop} (e : ∀ x, P x → R x)
    (v : Boundary.Line m i K) (u : SafeLine P v) : SafeLine R v := by
  cases v with
  | unit => trivial
  | method w =>
    cases w with
    | update => exact e _ u
    | _ => trivial

theorem input_imp {R : Cargo Rows Cols K → Prop} (e : ∀ x, P x → R x)
    (z : Listing.Label i) (v : Operand (m:=m) (K:=K) z)
    (u : SafeInput P Q z v) : SafeInput R Q z v := by
  cases z with
  | watch a =>
    change Option (Packet Rows Cols K) at v
    cases v with
    | none => trivial
    | some x => exact e x.2.2 u
  | batch a =>
    change Option (StepArg Rows Cols K) at v
    cases v with
    | none => trivial
    | some x =>
      cases x with
      | ask y _ | reply y _ => exact e y.2.2 u
      | prepare y => exact e y.2.1 u
      | «ref» | solve => exact u
  | _ => trivial

theorem Covered.transport {R : Cargo Rows Cols K → Prop} (e : ∀ x, P x → R x)
    (g : Covered h P Q l) : Covered h R Q l := by
  intro t u
  have k := g _ u
  generalize h.emit t = v at k ⊢
  cases v with
  | outer | control => trivial
  | line x => exact line_imp e _ k
  | service z a => exact input_imp e z _ k

end
end FastLDMI.Saved
