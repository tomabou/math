import FastLDMI.Audit.CallTree.History

/-! # Recursive input conversion, digit history, and extraction -/

namespace FastLDMI.CallTree.Recursive
open Numeric Numeric.Entry Global Scaling.DigitSteps
noncomputable section
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3200

variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p : Bank (rows i) i K} {v : Global.Vouchers} {k : Global.Prices}


def chainLog (p : Bank (rows i) i K) (j : Datum i K) (s : Raw.Bundle i K) (l : Tape p) :=
  [.unit (.calc (Logger.ingest p j)),.unit (.step .jump)] ++ body l ++
    [.unit (.step .jump),.unit (.step .store),.unit (.calc (Raw.deliver s))]

theorem chain_time (p : Bank (rows i) i K) (j : Datum i K) (s : Raw.Bundle i K) (l : Tape p) :
    sumCost (chainLog p j s l) = (Logger.ingest p j).time + 1 + sumCost (body l) + 1 + 1 +
      (Raw.deliver s).time := by
  rw [chainLog,sum_append,sum_append]
  simp only [sumCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Fragment.cost,Piece.ticks]
  omega

theorem chain_safe (w : Covered p v k) (j : Datum i K) (s : Raw.Bundle i K) (l : Tape p)
    (f) (h : f ∈ chainLog p j s l) : Fragment.safe f := by
  rw [chainLog,List.mem_append,List.mem_append] at h
  rcases h with (h | h) | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact trivial
  · exact body_safe w l f h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact trivial

structure Trace (p : Bank (rows i) i K) where
  last : Raw.Bundle i K
  tape : Tape p
  events : List Piece

def Trace.answer (q : Trace p) := (Raw.deliver q.last).val
def Trace.time (q : Trace p) := duration q.events

def steps (p : Bank (rows i) i K) (j : Datum i K) (q : Trace p) :=
  walk p j q.last q.tape ∧ Sequence (chainLog p j q.last q.tape) q.events

theorem unique (w : Covered p v k) {j : Datum i K} {a b : Trace p}
    (f : steps p j a) (g : steps p j b) : a = b := by
  cases a with
  | mk x i e =>
    cases b with
    | mk y l a =>
      obtain ⟨h,z⟩ := walk_unique w f.1 g.1
      change x = y at h
      change i = l at z
      subst y l
      have u : e = a := Sequence.unique (chain_safe w j x i) f.2 g.2
      subst a
      rfl

end
end FastLDMI.CallTree.Recursive
