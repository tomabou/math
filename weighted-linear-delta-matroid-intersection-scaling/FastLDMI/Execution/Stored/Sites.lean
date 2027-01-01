import FastLDMI.Execution.Stored.Works
import FastLDMI.Execution.Stored.Keeps

/-! # Watch and batch are the only sites using the cache -/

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

def AtSite (b : Book p) (P : Cargo Rows Cols K → Prop)
    (Q : Rig.Exposed Rows Cols K → Prop) (z : Listing.Label i) :=
  let s := Listing.atLabel b z
  ∃ e : s.body.Arg = Operand (m:=m) (K:=K) z,
    ∀ x y u, Need P b z x → s.body.run x y u →
      Holds (fun t => SafeInput P Q z (cast e t)) u

theorem combine (h : Matches b f)
    (w : ∀ α, AtSite b P Q (.watch α)) (u : ∀ α, AtSite b P Q (.batch α)) :
    Stable b P Q := by
  intro z
  have e := congrArg Roster.Method.domain (h z)
  cases z with
  | watch α => exact w α
  | batch α => exact u α
  | _ =>
    refine ⟨e,?_⟩
    intro x y l _ _ t _
    exact True.intro

theorem linked {n : ℕ}
    (r : Rig Rows Cols K n) (p : Finder.Plate.Process Rows Cols K)
    (g : MM.Kernels) (t : Marked.Handler Rows Cols K) :
    CellAudit.Linked r p (strip (Marked.control g t (r.side p))) :=
  ⟨rfl,rfl,rfl,rfl⟩

end
end FastLDMI.Saved
