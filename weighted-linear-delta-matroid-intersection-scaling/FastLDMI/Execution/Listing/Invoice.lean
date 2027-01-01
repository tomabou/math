import FastLDMI.Execution.Listing.Partition

/-! # An operand listing and the complete ordered record of its invocations -/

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

/-- Matching the input and output at every position, including repeated
jobs, plus the corresponding exact body cost and a unique operand list
for this fixed address. -/
def Matched (s : Segment b) (j : Job) :=
  s.performs j ∧ time s.words = j.ticks ∧
    ∀ u, (atLabel b s.name).Exec j u ↔ u = s.operands

theorem match_jobs {js : List Job} {ss : List (Segment b)} (a : Paired js ss) :
    List.Forall₂ (fun j s => Matched s j) js ss :=
  List.Forall₂.imp (fun _ _ h => ⟨h,Segment.time h,Segment.unique h⟩) a

structure Invoice (w : List Piece) (q : ProgramList b) : Prop where
  total : duration w = (q.map Instruction.ticks).sum
  positive : ∀ x ∈ q, 0 < x.ticks
  length : q.length ≤ duration w
  serviceSum : time (internal q) = ((jobs w).map Job.ticks).sum
  split : duration w = time (outside q) + ((jobs w).map Job.ticks).sum
  ordered : ∃ ss : List (Segment b),
    ss.length = (jobs w).length ∧ List.Forall₂ (fun j s => Matched s j) (jobs w) ss ∧
    internal q = ss.flatMap Segment.words

theorem Executes.invoice (d : Executes b w q) (h : Charged (lower q)) : Invoice w q := by
  obtain ⟨pos,len⟩ := lift_positive h
  obtain ⟨ss,a,e⟩ := d.ordered
  have r := match_jobs a
  exact ⟨d.clock,pos,len.trans_eq d.clock.symm,d.service_cost,d.parts,ss,r.length_eq.symm,r,e⟩

end
end FastLDMI.Listing
