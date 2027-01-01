import FastLDMI.Execution.Boundary.Table

/-! # Reconstructing an entire fixed-body table traversal as elementary instructions -/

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

open Script

def unitTape (m i : ℕ) (K : Type) (u : List UnitOp) : Tape m i K := u.map Line.unit

def cycle (ops : List UnitOp) : List UnitOp :=
  [.test,.index] ++ ops ++ [.write,.advance]

def passes (ops : List UnitOp) : ℕ → List UnitOp
  | 0 => [.test]
  | n+1 => cycle ops ++ passes ops n

def traversal (ops : List UnitOp) (n : ℕ) : List UnitOp :=
  [.setup,.load,.index] ++ passes ops n

variable {f : B → Script p A} {ops : List UnitOp}

theorem steps (h : ∀ j, (f j).tape = unitTape m i K ops) (l : List B) :
    sweep f l = unitTape m i K (passes ops l.length) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [sweep,h j,ih,List.length_cons,passes]
    simp [unitTape,cycle]

theorem traversal_eq (d : Axis B) (h : ∀ j, (f j).tape = unitTape m i K ops) :
    Script.rows f d = unitTape m i K (traversal ops d.len) := by
  rw [Script.rows,steps h]
  rfl

theorem passes_length (ops : List UnitOp) (n : ℕ) :
    (passes ops n).length = 1 + n * (ops.length + 4) := by
  induction n with
  | zero => simp [passes]
  | succ n ih =>
    rw [passes,List.length_append,ih,Nat.succ_mul]
    simp only [cycle,List.length_append,List.length_cons,List.length_nil]
    omega

theorem traversal_length (ops : List UnitOp) (n : ℕ) :
    (traversal ops n).length = 4 + n * (ops.length + 4) := by
  rw [traversal,List.length_append,passes_length]
  simp only [List.length_cons,List.length_nil]
  omega

variable [Field K] [DecidableEq K]

theorem elapsed_units (p : Bank m i K) (ops : List UnitOp) :
    elapsed p (unitTape m i K ops) = ops.length := by
  induction ops with
  | nil => rfl
  | cons e x ih =>
    change 1 + elapsed p (unitTape m i K x) = (e::x).length
    rw [ih,List.length_cons,add_comm]

theorem uniform {s : Script p A} {n : ℕ}
    (h : s.tape = unitTape m i K (traversal ops n)) :
    elapsed p s.tape = 4 + n * (ops.length+4) := by
  rw [h,elapsed_units,traversal_length]

end
end FastLDMI.Boundary
