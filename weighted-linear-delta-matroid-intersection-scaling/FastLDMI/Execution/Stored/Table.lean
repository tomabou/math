import FastLDMI.Execution.Stored.Cycle
import FastLDMI.Execution.Stored.Instruction

/-! # A stable book passes only supported operands to its services -/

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

def Need (P : Cargo Rows Cols K → Prop) (b : Book p) :
    (z : Listing.Label i) → (Listing.atLabel b z).Source → Prop
  | .watch _ => fun x => P x.2.2
  | .batch _ => fun x => P x.2.2
  | _ => fun _ => True

def Stable (b : Book p) (P : Cargo Rows Cols K → Prop)
    (Q : Rig.Exposed Rows Cols K → Prop) :=
  ∀ z, let s := Listing.atLabel b z
       ∃ e : s.body.Arg = Operand (m:=m) (K:=K) z,
        ∀ x y u, Need P b z x → s.body.run x y u →
          Holds (fun t => SafeInput P Q z (cast e t)) u

theorem watch {U : Type} (setup : Pulse U) (k : Packet Rows Cols K → Pulse B)
    {x : Packet Rows Cols K} {y : B} {l : Listing.Script (Option (Packet Rows Cols K))}
    (h : P x.2.2) (d : (Listing.bind setup (Listing.expr k)).run x y l) :
    Holds (Optional (fun x : Packet Rows Cols K => P x.2.2)) l := by
  obtain ⟨u,e,m⟩ := d
  rw [m,show u = Listing.input x from e.2]
  have a := Holds.argument (F:=fun x : Packet Rows Cols K => P x.2.2) (u:=x) h
  exact a.setup trivial (fun _ b => b)

theorem batch {U L : Type} (setup : Pulse U) (w : Protocol Rows Cols K)
    (data : Data (Fin n) L) (s : Keeps P Q w)
    {x y : Packet Rows Cols K} {l : Listing.Script (Option (StepArg Rows Cols K))}
    (h : P x.2.2) (d : (Listing.bind setup (Listing.Demand.body w data)).run x y l) :
    Holds (Optional (SafeStep P Q)) l := by
  obtain ⟨u,e,m⟩ := d
  rw [m]
  exact (s.run e h).2.setup trivial (fun _ b => b)

end
end FastLDMI.Saved
