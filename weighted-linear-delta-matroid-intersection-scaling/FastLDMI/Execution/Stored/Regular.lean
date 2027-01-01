import FastLDMI.Execution.Stored.Assemble
import FastLDMI.Audit.FiniteCargo.Device

/-! # Geometry fixes all column budgets prior to setup -/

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

theorem columns_min (h : Geometry m i N u d) : 2 < columns m i := by
  have := h.room
  unfold columns Entry.Code.width
  omega

theorem columns_short (r : Rig Rows Cols K n) : r.axes.len < columns m i := by
  rw [columns_eq r]
  exact Nat.lt_succ_self _

theorem assemble (r : Rig Rows Cols K n)
    (h : Matches b f)
    (s : Audit.Carry.Policies (ResidentAt r.solver n (columns m i)) p.high)
    (w : ∀ α, AtSite b (ResidentAt r.solver n (columns m i)) (Prepared r.solver n) (.watch α))
    (u : ∀ α, AtSite b (ResidentAt r.solver n (columns m i)) (Prepared r.solver n) (.batch α))
    (e : r.solver = σ) :
    Works b σ n := by
  rw [← e]
  exact ⟨s,combine h w u⟩

theorem fixed_policies {r : Rig Rows Cols K n}
    {z : Finder.Plate.Process Rows Cols K} {c : Marked.Controller Rows Cols K}
    {k : ℕ} {q : Rack Rows Cols K} (h : Geometry m i N u d)
    (s : CellAudit.ValidRack r z c d k q) (v : FiniteCargo.Uniform r q) :
    Audit.Carry.Policies (ResidentAt r.solver n (columns m i)) q :=
  policies s (v _ (columns_min h) (columns_short r))

end
end FastLDMI.Saved
