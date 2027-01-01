import FastLDMI.Execution.Stored.Simple

/-! # The packet read by watch and batch is the one on the page -/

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

def SafePage (P : Cargo Rows Cols K → Prop) (r : Pg) :=
  ∀ e, r.extra = some e → P e.2

namespace Honors
variable (r : Console.Arg m i K Γ (Raw.Page m i K)) (x : Γ)

theorem watch (a : SafePage P (r.val x)) : Honors h P Q (Console.watch r) x := by
  unfold Console.watch
  refine decode fun e t => ?_
  refine bind ?_ (fun _ _ _ => basic rfl)
  refine service (Allowed.basic rfl) ?_
  intro j l c
  obtain ⟨_,u,_⟩ := c
  rw [((Locals.Plan.exact _ _ _ _ _).mp u).1]
  exact a e t

theorem batch (a : SafePage P (r.val x)) : Honors h P Q (Console.batch r) x := by
  unfold Console.batch
  refine decode fun e t => ?_
  refine bind ?_ (fun _ _ _ => basic rfl)
  refine service (Allowed.basic rfl) ?_
  intro j l c
  obtain ⟨_,u,_⟩ := c
  rw [((Locals.Plan.exact _ _ _ _ _).mp u).1]
  exact a e t
end Honors

end
end FastLDMI.Saved
