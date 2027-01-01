import FastLDMI.Execution.Roster.Match

/-! # Exact change of alphabet for a matched book -/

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

variable {f : Action m i K}

namespace Matches

def index (h : Matches b f) (z : Listing.Label i) :
    (atLabel b z).body.Arg ≃ Operand (m:=m) (K:=K) z :=
  Method.convert (h z)

theorem service (h : Matches b f) (z : Listing.Label i)
    (x : (atLabel b z).body.Arg) :
    f z (h.index z x) = (atLabel b z).body.act x :=
  Method.perform (h z) x

def emit (h : Matches b f) : Listing.Instruction b → Word m i K
  | .outer x => .outer x
  | .line y => .line y
  | .control e => .control e
  | .service z x => .service z (h.index z x)

def link (h : Matches b f) : Word m i K → Listing.Instruction b
  | .outer x => .outer x
  | .line y => .line y
  | .control e => .control e
  | .service z x => .service z ((h.index z).symm x)

def alphabet (h : Matches b f) : Listing.Instruction b ≃ Word m i K where
  toFun := h.emit
  invFun := h.link
  left_inv x := by cases x <;> simp only [emit,link,Equiv.symm_apply_apply]
  right_inv x := by cases x <;> simp only [emit,link,Equiv.apply_symm_apply]

end Matches

end
end FastLDMI.Roster
