import FastLDMI.Execution.Roster.Operand

/-! # Service phases that carry real operands -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Roster
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}
open Listing Numeric.Machine
variable {U F L R : Type}

inductive Phase where
  | setup | atom | start | expand | commit | ask | prepare | handoff | solve | reply
  deriving DecidableEq

def pagePhase : Page.Arg A B → Phase
  | .start _ _ => .start
  | .expand _ _ => .expand
  | .commit _ _ _ => .commit

def trialPhase : Demand.Arg A U F X → Phase
  | .ask _ _ => .ask
  | .prepare _ => .prepare
  | .ref _ => .handoff
  | .solve _ => .solve
  | .reply _ _ => .reply

def first (f : A → Phase) : Option A → Phase
  | none => .setup
  | some a => f a

def phase : (z : Listing.Label i) → Operand (m:=m) (K:=K) z → Phase
  | .rebuild => first (fun _ => .atom)
  | .watch _ => first (fun _ => .atom)
  | .prepare _ => pagePhase
  | .batch _ => first trialPhase
  | _ => fun _ => .atom

def trial : List Phase := [.ask,.prepare,.handoff,.solve,.reply]

def rounds : ℕ → List Phase
  | 0 => trial
  | n+1 => trial ++ rounds n

theorem rounds_length (n : ℕ) : (rounds n).length = 5 * (n+1) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [rounds,List.length_append,h,show trial.length = 5 from rfl]
    omega

end
end FastLDMI.Roster
