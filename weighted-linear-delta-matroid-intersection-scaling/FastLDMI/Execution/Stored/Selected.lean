import FastLDMI.Execution.Stored.Mounted
import FastLDMI.Execution.Stored.Script

/-! # The fixed controls for the selected book -/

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

open Audit.ListingErase Reduction.Physical

private theorem propagate {p' : Bank m i K} {b' : Book p'}
    (e : p = p') (k : HEq b b') (r : Works b' σ n) : Works b σ n := by
  cases e
  cases eq_of_heq k
  exact r

universe w
private theorem heq_transport {a b : Type w} (e : a = b) (x : b) :
    HEq (Eq.mpr e x) x := by cases e; rfl

/-- The controller computes these two parameters from dimensions alone. -/
theorem configured {c M : ℕ} (z : Controls c N m i M)
    (K : Type) [Field K] [DecidableEq K] :
    (fun _ => Falcon.solve z.localDepth : Slate.Solver K) = Cache.SizePlan.solver K N ∧
      z.slots = Cache.SizePlan.room m i N := by
  unfold Controls.localDepth Controls.slots
  rw [z.property]
  exact ⟨rfl,rfl⟩

theorem normalized {c M : ℕ} (z : Controls c N m i M)
    (r : Works b (fun _ => Falcon.solve z.localDepth) z.slots) :
    Works b (Cache.SizePlan.solver K N) (Cache.SizePlan.room m i N) := by
  obtain ⟨e,f⟩ := configured z K
  rw [← e,← f]
  exact r

theorem direct (v : g.Valid) (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) :
    Works (Book.mounted v P h cfg src) (Cache.SizePlan.solver K N)
      (Cache.SizePlan.room m i N) :=
  normalized (stamp g.threshold N m i d.M).val (Saved.mounted v P h cfg src)

theorem install (v : g.Valid) (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) :
    Works (Book.installed (K:=K) v P h cfg) (Cache.SizePlan.solver K N)
      (Cache.SizePlan.room m i N) := by
  refine propagate ?_ ?_ (direct v P h cfg (lowerSource v K N))
  · rw [Concrete.build,Nat.strongRecOn_eq]
    rfl
  · unfold Book.installed
    exact (heq_transport _ _).trans (heq_transport _ _)

theorem choose (v : g.Valid) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Works (Book.selected v K n x y) (solver n x y K) (slots n x y) := by
  exact install (K:=K) v (g.program v)
    (Global.shape _ (prepareDims_chosen v.positive n x y)) (prepareDims g.degree n x y).out

theorem selected (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Works (clockBook a K n x y) (solver n x y K) (slots n x y) := by
  rw [clockBook_eq]
  exact choose a.property K n x y

end
end FastLDMI.Saved
