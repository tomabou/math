import FastLDMI.Execution.Stored.Sites

/-! # It suffices to identify the body of the batch method -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}
open Global.Cache Roster
local notation "Rows" => Tips m i
local notation "Cols" => Fin i
local notation "Pos" => Axes (Tips m i) (Fin i)
local notation "SlotsT" => Cache.Aux (Tips m i) (Fin i) n
local notation "MemT" => Archive m i K
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

variable [DecidableEq K] {p : Bank m i K} {b : Book p} {f : Roster.Action m i K}

variable {d : Global.Label m i} {g : Hardware}

theorem onBody {U : Type} (header : Pulse U) (w : Protocol Rows Cols K)
    (d : Global.Label m i) (α : Cols → ℤ) (s : Keeps P Q w)
    (eq : (Listing.atLabel b (.batch α)).body =
      Listing.bind header (Listing.Demand.body w d)) :
    AtSite b P Q (.batch α) := by
  change ∃ e : (Listing.atLabel b (.batch α)).body.Arg = Option (StepArg Rows Cols K),
    ∀ (x y : Packet Rows Cols K) u, P x.2.2 →
      (Listing.atLabel b (.batch α)).body.run x y u →
        Holds (fun t => Optional (SafeStep P Q) (cast e t)) u
  rw [eq]
  refine ⟨rfl,?_⟩
  exact fun _ _ _ a h => batch header w d s a h

end
end FastLDMI.Saved
