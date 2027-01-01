import FastLDMI.Movement.Routines

/-! # Combining local steps and closed calls in program order -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]
open Arbor Polar Motion
open Evaluation
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]
open Distance Numeric
variable [DecidableEq V]

structure Log (V T W K A : Type) where
  value : A
  path : Path V T W K

def Log.bill (z : Log V T W K A) := units z.path

def Log.result (z : Log V T W K A) : MM.Result A := ⟨z.value,z.bill⟩

def Log.within (z : Log V T W K A) (p : MM.Result A) : Prop :=
  z.value = p.value ∧ z.bill ≤ p.cost

def Log.projects (z : Log V T W K A) (p : MM.Result B) (f : B → A) : Prop :=
  z.value = f p.value ∧ z.bill ≤ p.cost

def issue (p : Routine V T W K A) : Log V T W K A :=
  ⟨(perform p).value,[Item.call p]⟩

theorem issue_cost (p : Routine V T W K A) : (issue p).bill = (perform p).cost :=
  units_call p

/-- The two clients need only a distance and an updated store. No
continuation is returned or executed by the new entry points. -/
abbrev Pair (V K : Type) := ℤ × Store V K

def strip (y : Epoch.Output V K) : Pair V K := (y.1,y.2.1)

def discard (y : ClosedCapsule.Output V K) : Pair V K := (y.1,y.2.1)

theorem strip_output (v : Axis V) (β : MM.Bank) (j : ℕ) (y : ClosedCapsule.Output V K) :
    strip (ClosedCapsule.output v β (Nat.succ_pos j) y) = discard y := rfl

end
end FastLDMI.Movement
