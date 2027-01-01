import FastLDMI.Execution.Listing.Label
import FastLDMI.Execution.Subcall.Receipt

/-! # Matching a job by procedure, input and output, independently of its clock -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

open CallTree

structure Application where
  A : Type
  B : Type
  op : Task A B
  x : A
  y : B

def target (j : Job) : Application := ⟨_,_,j.op,j.arg,j.effect.result⟩

def Slot.atIO (s : Slot) (x : s.Source) (y : s.Target) : Application :=
  ⟨_,_,s.op,x,y⟩

def Slot.Exec (s : Slot) (j : Job) (u : s.Operands) : Prop :=
  ∃ x y, s.atIO x y = target j ∧ s.body.run x y u

def Slot.transcript (s : Slot) (u : s.Operands) := project s.body.act u

variable {s : Slot} {j : Job} {u v : s.Operands}

theorem Slot.Exec.unique (d : s.Exec j u) (e : s.Exec j v) : u = v := by
  obtain ⟨x,y,a,h⟩ := d
  obtain ⟨x',y',a',h'⟩ := e
  have g := a.trans a'.symm
  unfold Slot.atIO at g
  cases g
  exact ((covers _).single h h').2

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}

theorem Slot.Exec.receipt (d : s.Exec j u) (e : b.Listed s.site) :
    b.Receipt j (s.transcript u) := by
  obtain ⟨x,y,a,h⟩ := d
  cases j with
  | mk S T op v pay =>
    cases pay with
    | mk z k exec =>
      unfold Slot.atIO target at a
      cases a
      exact ⟨s.site,e,(covers _).forward h⟩

theorem Slot.Exec.exact_time (d : s.Exec j u) (e : b.Listed s.site) :
    elapsed (s.transcript u) = j.ticks :=
  (d.receipt e).time

end
end FastLDMI.Listing
