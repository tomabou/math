import FastLDMI.Execution.Stored.Monotone
import FastLDMI.Execution.Stored.Capacity
import FastLDMI.Audit.Carry.Policies

/-! # A single column width for all pages and all services -/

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

def columns (m i : ℕ) := Entry.Code.width m i + (i+i) + 1

theorem columns_eq (r : Rig Rows Cols K n) : columns m i = r.axes.len + 1 := by
  rw [Axis.length_eq]
  simp only [columns,Point,Axes,Term,Tips,Fintype.card_fin,Fintype.card_sum]

structure Works (b : Book p) (σ : Slate.Solver K) (n : ℕ) : Prop where
  pages : Audit.Carry.Policies (ResidentAt σ n (columns m i)) p.high
  sites : Stable b (ResidentAt σ n (columns m i)) (Prepared σ n)


theorem Works.support {u : ℕ} (a : Works b σ u) (h : Matches b f)
    {d : 0 < m} {js : List (Console.Activity m i K)}
    (g : SafeRequests (ResidentAt σ u (columns m i)) js)
    {l : Listing.ProgramList b} (w : Console.Series b d js l) :
    Covered h (ResidentAt σ u (columns m i)) (Prepared σ u) l :=
  series a.sites h g w

end
end FastLDMI.Saved
