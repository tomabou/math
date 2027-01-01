import FastLDMI.Execution.Listing.Segment

/-! # One service body per job, in order and with no duplicate counting -/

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

theorem Step.ordered (d : Step b e q) :
    ∃ ss : List (Segment b), Paired (Boundary.call e).toList ss ∧
      internal q = ss.flatMap Segment.words := by
  cases d with
  | outer => exact ⟨[],.nil,rfl⟩
  | line => exact ⟨[],.nil,rfl⟩
  | @service j z u h =>
    refine ⟨[⟨z,u⟩],.cons h .nil,?_⟩
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,internal_emit]
    rfl

theorem Paired.append {js ks : List Job} {ss rs : List (Segment b)}
    (a : Paired js ss) (d : Paired ks rs) : Paired (js ++ ks) (ss ++ rs) := by
  induction a with
  | nil => exact d
  | cons h _ ih => exact .cons h ih

theorem Stream.ordered (d : Stream b v q) :
    ∃ ss : List (Segment b), Paired (v.filterMap Boundary.call) ss ∧
      internal q = ss.flatMap Segment.words := by
  induction d with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons a d ih =>
    obtain ⟨s,u,x⟩ := a.ordered
    obtain ⟨r,k,g⟩ := ih
    refine ⟨s ++ r,?_,by rw [internal_append,List.flatMap_append,x,g]⟩
    have f := u.append k
    rw [List.filterMap_cons]
    cases e : Boundary.call _ <;> rw [e] at f <;> exact f

theorem Executes.ordered (d : Executes b w q) :
    ∃ ss : List (Segment b), Paired (jobs w) ss ∧ internal q = ss.flatMap Segment.words := by
  obtain ⟨v,r,h⟩ := d
  rw [← r.projections.1]
  exact h.ordered

end
end FastLDMI.Listing
