import FastLDMI.Execution.Roster.Operand

/-! # Extensional correspondence of operand and expression families -/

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

abbrev Action (m i : ℕ) (K : Type) :=
  (z : Listing.Label i) → Operand (m:=m) (K:=K) z → Payment

/-- The input type and the resulting operation, kept together so
that agreement preserves the full value and fee simultaneously. -/
structure Method where
  domain : Type
  operation : domain → Payment

def readMethod (s : Listing.Slot) : Method := ⟨s.body.Arg,s.body.act⟩

def Matches (b : Book p) (f : Action m i K) : Prop :=
  ∀ z, readMethod (atLabel b z) = ⟨Operand (m:=m) (K:=K) z,f z⟩

namespace Method
variable {f : A → Payment} {g : B → Payment}

def convert (e : Method.mk A f = Method.mk B g) : A ≃ B :=
  Equiv.cast (congrArg Method.domain e)

theorem perform (e : Method.mk A f = Method.mk B g) (x : A) :
    g (convert e x) = f x := by
  cases e
  rfl

end Method

end
end FastLDMI.Roster
