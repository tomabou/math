import FastLDMI.Execution.Roster.Convert

/-! # Instruction by instruction correspondence, including the expression itself -/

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

def read (p : Bank m i K) (f : Action m i K) : Word m i K → Token
  | .outer x => .outer x
  | .line y => inlineLine p y
  | .control e => .control e
  | .service z x => .expr (f z x).2

def fee (p : Bank m i K) (f : Action m i K) : Word m i K → ℕ
  | .outer _ | .line (.unit _) | .control _ => 1
  | .line (.method g) => (Boundary.run p g).time
  | .service z x => (f z x).2.time

theorem price (p : Bank m i K) (f : Action m i K) (w : Word m i K) :
    (read p f w).ticks = fee p f w := by
  cases w with
  | line y => cases y <;> rfl
  | _ => rfl

namespace Matches
variable {f : Action m i K}

theorem read_emit (h : Matches b f) (q : Listing.Instruction b) :
    read p f (h.emit q) = q.lower := by
  cases q with
  | service z x => exact congrArg (fun e : Payment => Token.expr e.2) (h.service z x)
  | _ => rfl

theorem fee_emit (h : Matches b f) (q : Listing.Instruction b) :
    fee p f (h.emit q) = q.ticks := by
  rw [← price,h.read_emit,Listing.Instruction.same]

theorem read_map (h : Matches b f) (l : Listing.ProgramList b) :
    (l.map h.emit).map (read p f) = Listing.lower l := by
  rw [List.map_map,Listing.lower]
  exact congrArg (fun g => l.map g) (funext h.read_emit)

theorem fee_map (h : Matches b f) (l : Listing.ProgramList b) :
    (l.map h.emit).map (fee p f) = l.map Listing.Instruction.ticks := by
  rw [List.map_map]
  exact congrArg (fun g => l.map g) (funext h.fee_emit)

end Matches

end
end FastLDMI.Roster
