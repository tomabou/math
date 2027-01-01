import FastLDMI.Execution.Listing.Stream

/-! # Retaining every service occurrence, including equal neighboring requests -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {j : CallTree.Job} {l : List Token} {t : Tape} {z : Label i}
  {e : Boundary.Op m i K} {v : Boundary.Stream m i K} {q : ProgramList b}
  {w : List CallTree.Piece}

open CallTree

def inside : Instruction b → Bool
  | .control _ | .service _ _ => true
  | .outer _ | .line _ => false

def internal (q : ProgramList b) : ProgramList b := q.filter inside
def outside (q : ProgramList b) : ProgramList b := q.filter (fun x => !inside x)

theorem internal_append (u v : ProgramList b) :
    internal (u ++ v) = internal u ++ internal v := List.filter_append _ _

theorem internal_emit (b : Book p) (z : Label i) (u : (atLabel b z).Operands) :
    internal (emit b z u) = emit b z u := by
  unfold internal
  apply List.filter_eq_self.mpr
  intro a e
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
  cases x <;> rfl

structure Segment (b : Book p) where
  name : Label i
  operands : (atLabel b name).Operands

def Segment.words (s : Segment b) := emit b s.name s.operands

def Segment.performs (s : Segment b) (j : Job) :=
  (atLabel b s.name).Exec j s.operands

def Paired (js : List Job) (ss : List (Segment b)) :=
  List.Forall₂ (fun j s => s.performs j) js ss

theorem Segment.time {s : Segment b} (h : s.performs j) :
    Listing.time s.words = j.ticks := paid_emit h

theorem Segment.unique {s : Segment b} (h : s.performs j)
    (u : (atLabel b s.name).Operands) :
    (atLabel b s.name).Exec j u ↔ u = s.operands :=
  ⟨fun e => e.unique h,by rintro rfl; exact h⟩

end
end FastLDMI.Listing
