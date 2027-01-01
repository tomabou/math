import FastLDMI.Execution.Stored.Messages
import FastLDMI.Execution.Roster.Operand

/-! # A search cycle with explicit records and no vector evaluators as operands -/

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

abbrev StepArg (T I K : Type) :=
  Listing.Demand.Arg (Packet T I K) (Rig.Request T I K) (Rig.Exposed T I K)
    (Marked.Answer T I)

inductive Attempt (T I K : Type) (n : ℕ) : Type 1 where
  | ask (x : PayloadData T I K n) (bounds : ℕ × ℕ)
  | prepare (r : RequestData T I K n)
  | pass (v : SeenData T I K n)
  | solve (v : SeenData T I K n)
  | reply (x : PayloadData T I K n) (out : Marked.Answer T I)

def Attempt.argument (σ : Slate.Solver K) : Attempt T I K n → StepArg T I K
  | .ask x b => .ask (denotePacket σ x) b
  | .prepare r => .prepare (denoteRequest σ r)
  | .pass v => .ref (denoteSeen σ v)
  | .solve v => .solve (denoteSeen σ v)
  | .reply x a => .reply (denotePacket σ x) a

def SafeStep (P : Cargo T I K → Prop) (Q : Rig.Exposed T I K → Prop) : StepArg T I K → Prop
  | .ask x _ | .reply x _ => P x.2.2
  | .prepare r => P r.2.1
  | .ref v | .solve v => Q v

def Prepared (σ : Slate.Solver K) (n : ℕ) (v : Rig.Exposed T I K) :=
  Supplied σ (Cache.Aux T I n) v.2.2.1

theorem step_view {x : StepArg T I K}
    (h : SafeStep (Resident σ n) (Prepared σ n) x) :
    ∃ d : Attempt T I K n, d.argument σ = x := by
  cases x with
  | ask x b =>
    obtain ⟨d,e⟩ := packet_view (x:=x) h
    exact ⟨.ask d b,congrArg (fun v => Listing.Demand.Arg.ask v b) e⟩
  | prepare x =>
    obtain ⟨d,e⟩ := request_view (x:=x) h
    exact ⟨.prepare d,congrArg Listing.Demand.Arg.prepare e⟩
  | ref x =>
    obtain ⟨d,e⟩ := seen_view (x:=x) h
    exact ⟨.pass d,congrArg Listing.Demand.Arg.ref e⟩
  | solve x =>
    obtain ⟨d,e⟩ := seen_view (x:=x) h
    exact ⟨.solve d,congrArg Listing.Demand.Arg.solve e⟩
  | reply x a =>
    obtain ⟨d,e⟩ := packet_view (x:=x) h
    exact ⟨.reply d a,congrArg (fun v => Listing.Demand.Arg.reply v a) e⟩

end
end FastLDMI.Saved
