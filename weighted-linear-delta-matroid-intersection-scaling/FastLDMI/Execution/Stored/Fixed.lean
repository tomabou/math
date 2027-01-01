import FastLDMI.Execution.Stored.Capacity
import FastLDMI.Audit.FiniteCargo.Racks
import FastLDMI.Audit.Carry.Policies

/-! # Reconciling the operational and storage invariants on the same cache -/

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

variable [Fintype T] [Fintype I] [DecidableEq K] {r : Rig T I K n}
    {L : ℕ} {G : Cargo T I K}

theorem ResidentAt.fixed (s : ResidentAt r.solver n L G) : FiniteCargo.Fixed r L G := by
  rcases s.sound with e | ⟨w,e,_,c⟩
  · exact Or.inl e
  exact Or.inr ⟨w,e,c⟩

theorem joint (a : Kept r G) (b : FiniteCargo.Fixed r L G) :
    ResidentAt r.solver n L G := by
  rcases a with e | ⟨x,k,s⟩
  · exact Or.inl e
  rcases b with e | ⟨y,u,w⟩
  · exact Or.inl e
  have g := stored_injective (u.symm.trans k)
  subst y
  obtain ⟨c,j,m⟩ := represent s (l:=L) w
  exact Or.inr ⟨c,j,k.trans (congrArg (Cache.stored (n:=n)) m.symm)⟩

variable {rig : Rig (Fin m) I K n} {f : Finder.Plate.Process (Fin m) I K}
    {c : Marked.Controller (Fin m) I K} {d : Data (Fin m) I}
    {q : Rack (Fin m) I K} {k : ℕ}

theorem policies (a : ValidRack rig f c d k q) (b : FiniteCargo.FixedRack rig L q) :
    Audit.Carry.Policies (ResidentAt rig.solver n L) q where
  boot x y t e := joint (a.boot x y t e) (b.boot x y t e)
  watch α x y t e := joint (a.watch α x y t e) (b.watch α x y t e)
  refresh l X G s := joint (a.refresh l X G s.kept) (b.refresh l X G s.fixed)
  batch α x y t s u := joint (a.batch α x y t s.kept u).1 (b.batch α x y t s.fixed u)

end
end FastLDMI.Saved
