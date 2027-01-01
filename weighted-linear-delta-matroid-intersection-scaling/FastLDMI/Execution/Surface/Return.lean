import FastLDMI.Execution.Surface.Pieces
import FastLDMI.Audit.CallTree.Handler

/-! # The four projections and stores at the end of each digit -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

def returned : List OuterOp :=
  [.inr .right,.inr .left,.inr .writeLeft,.inr .writeRight]

def summary {X S : Type} {m : ℕ} {p : Scaling.Routines X S m} :
    Whole.Event p → List OuterOp
  | .reduction e => [.inl e]
  | .scaling (.unit o) => [.inr o]
  | .scaling (.first ..) | .scaling (.next ..) => returned

open Numeric Numeric.Dispatch Numeric.Entry
namespace Handler
variable {K X : Type} {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m} {s : Source m i K X}

def childOp (a : Handler C E) (u : Leaf C E) := (a.content u).outlineOf

theorem entry_hidden (a : Handler C E) (l : List (Creation C)) :
    (l.map .entry).flatMap a.childOp = [] := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> exact ih

theorem engine_hidden (a : Handler C E) (l : Log E) :
    (l.map .engine).flatMap a.childOp = [] := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> exact ih

theorem child_summary [Field K] (a : Handler C E) (d : Child C E h s) :
    d.log.flatMap a.childOp = returned := by
  rw [Child.log,d.final_ops]
  simp only [List.flatMap_append,entry_hidden,engine_hidden]
  rfl

end Handler

end
end FastLDMI.CallTree

