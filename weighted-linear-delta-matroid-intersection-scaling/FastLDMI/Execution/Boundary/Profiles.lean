import FastLDMI.Execution.Boundary.Uniform
import FastLDMI.Execution.Boundary.Move
import FastLDMI.Execution.Boundary.Memory
import FastLDMI.Execution.Boundary.Renew

/-! # Exact fixed-body charges for the five integer and mark tables -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]
open Script
variable (p)

def sumPricesBody : List UnitOp :=
  [.load,.index,.fetch,.store,.load,.index,.fetch,.store,.load,.load,.add]

omit [Field K] [DecidableEq K] in
theorem sumPrices_tape (b d : T → ℤ) :
    (sumPrices p b d).tape = unitTape m i K (traversal sumPricesBody p.cfg.left.len) := by
  unfold sumPrices Script.table
  apply traversal_eq
  intro
  rfl

theorem sumPrices_cost (b d : T → ℤ) :
    (addPrice p.cfg.left b d).time = 4 + p.cfg.left.len * 15 := by
  rw [← (sumPrices_eq p b d).clock]
  exact uniform (sumPrices_tape p b d)

def decodeBody : List UnitOp :=
  [.load,.index,.fetch,.store,.load,.store,.half,.store,.load,.store,.half,.store,.load,.load,.add]

omit [Field K] [DecidableEq K] in
theorem decode_tape (l : ℤ) (c : I → ℤ) :
    (decode p l c).tape = unitTape m i K (traversal decodeBody p.cfg.right.len) := by
  unfold decode Script.table
  apply traversal_eq
  intro
  rfl

theorem decode_cost (l : ℤ) (c : I → ℤ) :
    (decodeDigits p.cfg.right l c).time = 4 + p.cfg.right.len * 19 := by
  rw [← (decode_eq p l c).clock]
  exact uniform (decode_tape p l c)

def renewBody : List UnitOp :=
  [.load,.index,.fetch,.store,.load,.store,.seal]

omit [Field K] [DecidableEq K] in
theorem renew_tape (c : I → Scaling.Mark) :
    (renew p c).tape = unitTape m i K (traversal renewBody p.cfg.right.len) := by
  unfold renew Script.table
  apply traversal_eq
  intro
  rfl

theorem renew_cost (c : I → Scaling.Mark) :
    (Flux.renew p.cfg.right c).time = 4 + p.cfg.right.len * 11 := by
  rw [← (renew_eq p c).clock]
  exact uniform (renew_tape p c)

def weightsBody : List UnitOp :=
  [.load,.index,.fetch,.store,.load,.store,.load,.index,.fetch,.store,.load,.load,.sub,.store,.load,.load,.add,.store,.load,.load,.add]

omit [Field K] [DecidableEq K] in
theorem weights_tape (a : I → ℤ) (c : I → Scaling.Mark) :
    (weights p a c).tape = unitTape m i K (traversal weightsBody p.cfg.right.len) := by
  unfold weights Script.table
  apply traversal_eq
  intro
  rfl

theorem weights_cost (a : I → ℤ) (c : I → Scaling.Mark) :
    (Flux.weights p.cfg.right a c).time = 4 + p.cfg.right.len * 25 := by
  rw [← (weights_eq p a c).clock]
  exact uniform (weights_tape p a c)

def terminalBody : List UnitOp :=
  [.seal,.store,.load,.index,.fetch,.store,.load,.negate]

omit [Field K] [DecidableEq K] in
theorem terminal_tape (s : Entry.Seed m i K) :
    (terminal p s).tape = unitTape m i K (traversal terminalBody p.cfg.left.len) := by
  unfold terminal Script.table
  apply traversal_eq
  intro
  rfl

theorem terminal_cost (s : Entry.Seed m i K) :
    (terminalPrice p.cfg.left s).time = 4 + p.cfg.left.len * 12 := by
  rw [← (terminal_eq p s).clock]
  exact uniform (terminal_tape p s)

end
end FastLDMI.Boundary
