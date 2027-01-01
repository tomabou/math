import FastLDMI.Execution.Stored.Plain
import FastLDMI.Execution.Console.Raise

/-! # The update in the lift sees the previously selected cache -/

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

theorem Tidy.lift (r : Locals.Source m i K Γ Pg) (d : Locals.Source m i K Γ (Rows → ℤ))
    (e : Locals.Source m i K Γ (Extra Rows Cols K))
    (j : Locals.Source m i K Γ (Moved Rows Cols K (Fin m) × Square Rows Cols K))
    (x : Γ) (good : P (e.val p x).2) :
    Tidy P ((Locals.lift r d e j).eval p x).tape := by
  unfold Locals.lift
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind (Tidy.basic _ _ rfl) ?_
  refine Tidy.bind ?_ (Tidy.basic _ _ rfl)
  intro u hu
  rw [List.mem_singleton.mp hu]
  exact good

def Allowed (P : Cargo Rows Cols K → Prop)
    (p : Bank m i K) (a : Console.Input m i K Γ A) (x : Γ) :=
  Tidy P (a.program.eval p (a.arg.val x)).tape

theorem Allowed.basic {a : Console.Input m i K Γ A} {x : Γ} (u : plain a.program = true) :
    Allowed P p a x :=
  Tidy.basic _ _ u

theorem Allowed.read {a : Console.Input m i K Γ A} {x : Γ} {y : A}
    (u : Allowed P p a x) (v : a.Read b x y l) : Covered h P Q l := by
  obtain ⟨w,g,d⟩ := v
  intro t ht
  rw [d,((Locals.Plan.exact _ _ _ _ _).mp g).2] at ht
  obtain ⟨j,e,d⟩ := List.mem_map.mp ht
  rw [← d]
  exact u j e

end
end FastLDMI.Saved
