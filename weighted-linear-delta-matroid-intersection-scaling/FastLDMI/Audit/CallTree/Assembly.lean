import FastLDMI.Audit.CallTree.Prepare

/-! # Instruction order and subcall clocks of entry construction -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


inductive Creation (C : StorageOps m i K X) where
  | field (step : Steps.Event)
  | build (step : Steps.Event)
  | forest (x : X) (r : Paid C.forest x)
  | mount (z : Launch m i K) (r : Paid C.mount z)

def Creation.time : Creation C → ℕ
  | .field _ => 1
  | .build _ => 1
  | .forest _ r => r.ticks
  | .mount _ r => r.ticks

def subtotal (l : List (Creation C)) := (l.map Creation.time).sum

omit [Field K] in
theorem subtotal_append (a b : List (Creation C)) :
    subtotal (a ++ b) = subtotal a + subtotal b := by simp [subtotal]

omit [Field K] in
theorem subtotal_build (C : StorageOps m i K X) (e : List Steps.Event) :
    subtotal (e.map (Creation.build (C:=C))) = e.length := by
  induction e with
  | nil => rfl
  | cons v e ih =>
    change 1 + subtotal (e.map (Creation.build (C:=C))) = _
    rw [ih,List.length_cons,Nat.add_comm]

namespace Material

variable {s : Source m i K X}

/-- Three projections reach the retained store. After release, keep the
forest reference and use the retained old answer and fresh bundle to
read the mask and fee array. Two pairs form the warm start triple. -/
def before : Material C h s → List (Creation C)
  | .first _ _ => []
  | .next x r _ =>
    [.field .load,.field .load,.field .load,.forest x.2.2.raw r,.field .store,
      .field .load,.field .load,.field .load,.field .load,
      .field .store,.field .store,.field .store,.field .store]

def releaseTime : Material C h s → ℕ
  | .first _ _ => 0
  | .next _ r _ => r.ticks

def extra : Source m i K X → ℕ
  | .first _ => 0
  | .next _ => 12

theorem before_time (a : Material C h s) :
    subtotal a.before = extra s + a.releaseTime := by
  cases a with
  | first => rfl
  | next => simp [before,subtotal,Creation.time,extra,releaseTime];omega

/-- Read the entry argument, execute its compiled expression, save
the seed, form the mount pair, call the store and return the two handles. -/
def log (a : Material C h s) : List (Creation C) :=
  a.before ++ [.field .load] ++ a.seed.events.map Creation.build ++
    [.field .store,.field .load,.field .load,.field .store,.field .store,
      .mount a.args a.mounted,.field .load,.field .store,.field .store]

def time (a : Material C h s) := subtotal a.log

theorem time_eq (a : Material C h s) :
    a.time = extra s + a.releaseTime + 9 + a.seed.events.length + a.mounted.ticks := by
  simp only [time,log,subtotal_append,subtotal_build,before_time]
  simp only [subtotal,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Creation.time]
  omega

end Material

end FastLDMI.CallTree
