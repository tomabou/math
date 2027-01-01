import FastLDMI.Audit.CallTree.Child

/-! # Time from the child executions, with administrative operations in order -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


inductive Leaf (C : StorageOps m i K X) (E : ChartEngine m i K X) where
  | entry (e : Creation C)
  | engine (e : Item E)
  | retrieval (x : X) (r : Paid C.read x)
  | finalOp (o : Scaling.DigitSteps.Op)
  | field (e : Steps.Event)

def Leaf.ticks : Leaf C E → ℕ
  | .entry e => e.time
  | .engine i => i.cost.total
  | .retrieval _ r => r.ticks
  | .finalOp _ => 1
  | .field _ => 1

def price (l : List (Leaf C E)) := (l.map Leaf.ticks).sum

omit [Field K] in
theorem price_append (a b : List (Leaf C E)) : price (a ++ b) = price a + price b := by
  simp [price]

omit [Field K] in
theorem price_entry (E : ChartEngine m i K X) (l : List (Creation C)) :
    price (l.map (Leaf.entry (E:=E))) = subtotal l := by
  simp only [price,List.map_map,subtotal]
  rfl

omit [Field K] in
theorem price_engine (C : StorageOps m i K X) (l : Log E) :
    price (l.map (Leaf.engine (C:=C))) = (tally l).total := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change i.cost.total + price (l.map (Leaf.engine (C:=C))) = _
    rw [ih,tally]
    simp only [Clock.total,Clock.add_basic,Clock.add_physical]
    omega

namespace Child
variable {s : Source m i K X}

/-- The first jump enters the engine. After its last instruction the
second jump reaches the reader. Read a handle, execute, return its handle
and package it with the terminal node. A final jump enters the projection. -/
def log (d : Child C E h s) : List (Leaf C E) :=
  d.start.log.map .entry ++ [.field .jump] ++ d.numerical.map .engine ++
    [.field .jump,.field .load,.retrieval d.last.raw d.read,.field .store,
      .field .store,.field .store,.field .jump] ++ d.project.log.map .finalOp

def time (d : Child C E h s) := price d.log

theorem time_eq (d : Child C E h s) :
    d.time = d.start.time + ((tally d.numerical).total +
      (2 + d.read.ticks + 2 + 4 + 1) + 1) + 1 := by
  simp only [time,log,price_append,price_engine,price_entry,final_ops,Material.time]
  simp only [price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Leaf.ticks]
  omega

/-- Fixed overhead is 20 for the first call and 32 for subsequent calls.
Each other summand refers to instructions or executions on this path. -/
theorem split_time (d : Child C E h s) :
    d.time = 20 + Material.extra s + d.start.releaseTime +
      d.start.seed.events.length + d.start.mounted.ticks +
      (code d.numerical).length + commandTime (commands d.numerical) + d.read.ticks := by
  rw [time_eq,Material.time_eq,split_clock,Clock.total]
  dsimp only
  omega

end Child

end FastLDMI.CallTree
