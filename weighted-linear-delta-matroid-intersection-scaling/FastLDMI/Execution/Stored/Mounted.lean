import FastLDMI.Execution.Stored.Dispatch

/-! # Every mounted controller uses only recorded operands -/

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

variable (v : g.Valid)

theorem paged (h : Geometry m i N u d) (src : Finder.Tied.Source K) :
    let x := (stamp g.threshold N m i d.M).val
    let r := resize x.slots_ok (g.raw K h x)
    Audit.Carry.Policies (ResidentAt r.solver x.slots (columns m i)) (g.device v h src) :=
  fixed_policies h (CellAudit.device g v h src) (FiniteCargo.device_uniform g v h src)

theorem mounted (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) :
    let x := (stamp g.threshold N m i d.M).val
    Works (Book.mounted v P h cfg src) (fun _ => Falcon.solve x.localDepth) x.slots :=
  assemble (resize (stamp g.threshold N m i d.M).val.slots_ok
    (g.raw K h (stamp g.threshold N m i d.M).val)) (Roster.mounted v P h cfg src)
    (paged v h src) (on_watch v P h cfg src) (on_batch v P h cfg src)
    (CellAudit.solver_fixed g h (stamp g.threshold N m i d.M).val)

end
end FastLDMI.Saved
