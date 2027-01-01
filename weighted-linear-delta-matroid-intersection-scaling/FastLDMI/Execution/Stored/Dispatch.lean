import FastLDMI.Execution.Stored.Regular
import FastLDMI.Execution.Roster.Mounted

/-! # Mounted watch and batch methods preserve represented operands -/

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
open Global.Cache Roster Tier.Emit
local notation "Rows" => Tips m i
local notation "Cols" => Fin i
local notation "Pos" => Axes (Tips m i) (Fin i)
local notation "SlotsT" => Cache.Aux (Tips m i) (Fin i) n
local notation "MemT" => Archive m i K
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

variable [DecidableEq K] {p : Bank m i K} {b : Book p} {f : Roster.Action m i K}

variable {d : Global.Label m i} {g : Hardware}

variable (v : g.Valid)

theorem on_watch (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) (α : Fin i → ℤ) :
    let x := (stamp g.threshold N m i d.M).val
    let r := resize x.slots_ok (g.raw K h x)
    AtSite (Book.mounted v P h cfg src) (ResidentAt r.solver x.slots (columns m i))
      (Prepared r.solver x.slots) (.watch α) := by
  let header := stamp g.threshold N m i d.M
  let x := header.val
  let r := resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies src)
    (ordinal _) (ordinal _) v.functional x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) d.M x.maxDepth h.size.pos
  let c := strip (Marked.control g.kernels t (r.side (Platter.procedure find)))
  refine ⟨rfl,?_⟩
  intro x y l a w
  exact watch header (Marked.watchProgram c α) a w

theorem on_batch (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) (α : Fin i → ℤ) :
    let x := (stamp g.threshold N m i d.M).val
    let r := resize x.slots_ok (g.raw K h x)
    AtSite (Book.mounted v P h cfg src) (ResidentAt r.solver x.slots (columns m i))
      (Prepared r.solver x.slots) (.batch α) := by
  intro x r
  let header := stamp g.threshold N m i d.M
  let find := Platter.Concrete.search (g.plan m i N x.useTies src)
    (ordinal _) (ordinal _) v.functional x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) d.M x.maxDepth h.size.pos
  let c := strip (Marked.control g.kernels t (r.side (Platter.procedure find)))
  have k := keeps (r:=r) (c:=c) find (linked r (Platter.procedure find) g.kernels t)
    (columns_min h) (columns_short r) α
  exact onBody header (Upper.search c r find α) d α k rfl

end
end FastLDMI.Saved
