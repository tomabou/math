import FastLDMI.Execution.Stored.Fixed
import FastLDMI.Execution.Stored.Table

/-! # Preservation by each actual demand and response -/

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
variable [DecidableEq T] [DecidableEq I]
local notation "Ix" => Axes T I
local notation "Ax" => Cache.Aux T I n

variable [Fintype I] [DecidableEq K] {L : ℕ}
    {r : Rig (Fin m) I K n} {c : Marked.Controller (Fin m) I K}

theorem keeps (find : Rig.Exposed (Fin m) I K → Pulse (Marked.Answer (Fin m) I))
    (h : Linked r (Platter.procedure find) c) (a : 2 < L) (e : r.axes.len < L)
    (α : I → ℤ) :
    Keeps (ResidentAt r.solver n L) (Prepared r.solver n) (Upper.search c r find α) where
  ask := fun _ _ b => b
  prepare := by
    intro x y p g
    exact Kept.prepare (ResidentAt.kept (r:=r) p) x.1 x.2.2 g
  reply := by
    intro x o s
    apply joint (r:=r)
    · exact h.response α x s.kept o
    exact FiniteCargo.Fixed.response h a e α x s.fixed o

end
end FastLDMI.Saved
