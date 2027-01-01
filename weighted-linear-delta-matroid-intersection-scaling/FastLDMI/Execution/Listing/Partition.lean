import FastLDMI.Execution.Listing.Pairing
import FastLDMI.Execution.Subcall.PaidTrace

/-! # Disjoint sums of service costs and all remaining steps -/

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

theorem time_append (u v : ProgramList b) : time (u ++ v) = time u + time v := by
  simp [time]

theorem time_cons (e : Instruction b) (u : ProgramList b) :
    time (e :: u) = e.ticks + time u := by simp [time]

theorem partition (q : ProgramList b) : time q = time (outside q) + time (internal q) := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    cases e : inside a <;>
      simp only [internal,outside,List.filter_cons,e,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_true,if_false,time_cons] at *
    all_goals omega

theorem Paired.sum {js : List Job} {ss : List (Segment b)} (a : Paired js ss) :
    time (ss.flatMap Segment.words) = (js.map Job.ticks).sum := by
  induction a with
  | nil => rfl
  | cons h _ ih =>
    rw [List.flatMap_cons,time_append,Segment.time h,ih,List.map_cons,List.sum_cons]

theorem Executes.service_cost (d : Executes b w q) :
    time (internal q) = ((jobs w).map Job.ticks).sum := by
  obtain ⟨_,u,e⟩ := d.ordered
  rw [e,u.sum]

theorem Executes.parts (d : Executes b w q) :
    duration w = time (outside q) + ((jobs w).map Job.ticks).sum := by
  rw [d.clock,partition,d.service_cost]

theorem lift_positive (h : Charged (lower q)) :
    (∀ x ∈ q, 0 < x.ticks) ∧ q.length ≤ time q := by
  constructor
  · intro x e
    exact (h x.lower (List.mem_map_of_mem e)).trans_eq x.same
  · rw [time_eq]
    simpa only [lower,List.length_map] using h.length_le

end
end FastLDMI.Listing
