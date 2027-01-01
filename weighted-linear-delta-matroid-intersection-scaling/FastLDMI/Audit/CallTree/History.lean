import FastLDMI.Audit.CallTree.Frame

/-! # An operational log for the digit part of the recursive routine -/

namespace FastLDMI.CallTree.Recursive
open Numeric Numeric.Entry Global Scaling.DigitSteps
noncomputable section
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3200

variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p : Bank (rows i) i K} {v : Global.Vouchers} {k : Global.Prices}


abbrev Tape (p : Bank (rows i) i K) := List (Event p)

def spine (l : Tape p) : Scaling.DigitSteps.Log (Raw.report p) := l.map block
def body (l : Tape p) : List Fragment := l.flatMap frames

theorem body_time (l : Tape p) : sumCost (body l) = ticks (spine l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change sumCost (frames e ++ body l) = (block e).cost + ticks (spine l)
    rw [sum_append,frame_time,ih]

theorem body_safe (w : Covered p v k) (l : Tape p) (f) (h : f ∈ body l) : Fragment.safe f := by
  obtain ⟨e,_,q⟩ := List.mem_flatMap.mp h
  exact frame_safe w e f q

theorem present (l : Scaling.DigitSteps.Log (Raw.report p)) : ∃ t : Tape p, spine t = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons e l ih =>
    obtain ⟨a,rfl⟩ := onto p e
    obtain ⟨b,rfl⟩ := ih
    exact ⟨a::b,rfl⟩

def walk (p : Bank (rows i) i K) (j : Datum i K) (s : Raw.Bundle i K) (l : Tape p) :=
  execute (Scaling.Driver.program (Raw.report p)) (Logger.ingest p j).val s (spine l)

theorem solve_iff (p : Bank (rows i) i K) (j : Datum i K) (s : Raw.Bundle i K) (n : ℕ) :
    Scaling.Driver.solve (Raw.report p) (Logger.ingest p j).val s n ↔
      ∃ l : Tape p, walk p j s l ∧ sumCost (body l) = n := by
  rw [driver_iff]
  constructor
  · rintro ⟨l,h,rfl⟩
    obtain ⟨t,rfl⟩ := present l
    exact ⟨t,h,body_time _⟩
  · rintro ⟨l,h,rfl⟩
    exact ⟨_,h,(body_time _).symm⟩

theorem walk_unique (w : Covered p v k) {j : Datum i K} {s y : Raw.Bundle i K}
    {l a : Tape p} (h : walk p j s l) (t : walk p j y a) : s = y ∧ l = a := by
  obtain ⟨q,r⟩ := single (Scaling.Driver.program (Raw.report p)) (Raw.report_det w) h t
  exact ⟨q,List.map_injective_iff.mpr (one w) r⟩

end
end FastLDMI.CallTree.Recursive
