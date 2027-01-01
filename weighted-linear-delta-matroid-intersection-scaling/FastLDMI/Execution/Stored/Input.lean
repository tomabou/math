import FastLDMI.Execution.Stored.Attempt

/-! # Finite data at all eleven service addresses -/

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

def Input (m i : ℕ) (K : Type) (n : ℕ) : Listing.Label i → Type 1
  | .watch _ => Option (PayloadData (Tips m i) (Fin i) K n)
  | .batch _ => Option (Attempt (Tips m i) (Fin i) K n)
  | z => ULift.{1} (Operand (m:=m) (K:=K) z)

def input (σ : Slate.Solver K) (n : ℕ) :
    (z : Listing.Label i) → Input m i K n z → Operand (m:=m) (K:=K) z
  | .watch _ => Option.map (denotePacket σ)
  | .batch _ => Option.map (Attempt.argument σ)
  | .harvest => ULift.down
  | .rebuild => ULift.down
  | .prepare _ => ULift.down
  | .sizes => ULift.down
  | .individual => ULift.down
  | .trial _ => ULift.down
  | .advance => ULift.down
  | .high => ULift.down
  | .low _ => ULift.down

def Optional (g : A → Prop) : Option A → Prop
  | none => True
  | some a => g a

def SafeInput (P : Cargo Rows Cols K → Prop) (Q : Rig.Exposed Rows Cols K → Prop) :
    (z : Listing.Label i) → Operand (m:=m) (K:=K) z → Prop
  | .watch _ => Optional (fun x : Packet Rows Cols K => P x.2.2)
  | .batch _ => Optional (SafeStep P Q)
  | _ => fun _ => True

theorem input_view {z : Listing.Label i} {x : Operand (m:=m) (K:=K) z}
    (h : SafeInput (Resident σ n) (Prepared σ n) z x) :
    ∃ d : Input m i K n z, input σ n z d = x := by
  cases z with
  | watch α =>
    cases x with
    | none => exact ⟨none,rfl⟩
    | some x =>
      obtain ⟨v,e⟩ := packet_view (x:=x) h
      exact ⟨some v,congrArg some e⟩
  | batch α =>
    cases x with
    | none => exact ⟨none,rfl⟩
    | some x =>
      obtain ⟨v,e⟩ := step_view (x:=x) h
      exact ⟨some v,congrArg some e⟩
  | _ => exact ⟨ULift.up x,rfl⟩

end
end FastLDMI.Saved
