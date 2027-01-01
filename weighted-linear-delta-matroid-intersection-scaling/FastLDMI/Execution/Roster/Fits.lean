import FastLDMI.Execution.Roster.Phase

/-! # The four possible shapes and their local control bounds -/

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

def checkBound (D : ℕ) := (Margin.testCode D).bound

theorem checkBound_eq (D : ℕ) : checkBound D = 29 + 5 * D := by
  simp only [checkBound,Margin.testCode,Machine.Prog.cast,Machine.Prog.branch,Machine.Prog.lt,Machine.Prog.le,Machine.Prog.atom,
    Machine.Prog.left,Machine.Prog.right,Machine.Prog.copy,Machine.Prog.snd,Machine.Prog.fst,Machine.Prog.low,Machine.Prog.times,Machine.Prog.pair,
    Machine.Prog.seq,Margin.power_size]
  omega

def pageRun (k : ℕ) : List Phase :=
  .start :: List.replicate (k+1) .expand ++ [.commit]

/-- In either loop, k counts the repetitions before the terminal pass.
The two bounds count just control, never the time inside a phase. -/
def Fits (D : ℕ) : Listing.Label i → List Phase → ℕ → Prop
  | .prepare _,u,c => ∃ k, u = pageRun k ∧
    12 + 15*(k+1) ≤ c ∧ c ≤ 18 + (21 + checkBound D)*(k+1)
  | .batch _,u,c => ∃ k, u = .setup :: rounds k ∧
    2 + 26*(k+1) ≤ c ∧ c + 53 ≤ 186*(k+1)
  | .rebuild,u,c | .watch _,u,c => u = [.setup,.atom] ∧ c = 1
  | _,u,c => u = [.atom] ∧ c = 0

end
end FastLDMI.Roster
