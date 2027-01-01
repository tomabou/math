import FastLDMI.Audit.CallTree.Handler
import FastLDMI.Audit.CallTree.Flatten

/-! # Flattening an entire execution into physical action pieces -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric.Entry
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] {n x y : ℕ} {v : Backend n x y K}


namespace Handler

def bottom (a : Handler v.storage v.engine) : Bottom v → Fragment
  | .reduction e => .unit (.reduction e)
  | .scaling o => .unit (.digit o)
  | .nested l => a.content l

def pieces (a : Handler v.storage v.engine) (f : Forest v) :=
  (leaves f).map (bottom a)

omit [Field K] in
theorem bottom_cost (a : Handler v.storage v.engine) (e : Bottom v) :
    (bottom a e).cost = e.cost := by
  cases e with
  | reduction | scaling => rfl
  | nested l => exact a.content_cost l

omit [Field K] in
theorem bottom_safe {a : Handler v.storage v.engine} (d : a.Safe) (e : Bottom v) :
    (bottom a e).safe := by
  cases e with
  | reduction | scaling => exact trivial
  | nested l => exact content_safe d l

theorem sum (a : Handler v.storage v.engine) (f : Forest v) :
    sumCost (pieces a f) = total f := by
  unfold sumCost pieces total
  rw [List.map_map]
  have h : Fragment.cost ∘ bottom a = Bottom.cost := funext (bottom_cost a)
  rw [h]

theorem covered {a : Handler v.storage v.engine} (d : a.Safe) (f : Forest v)
    (z) (h : z ∈ pieces a f) : Fragment.safe z := by
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
  exact bottom_safe d l

theorem plays (a : Handler v.storage v.engine) (f : Forest v) :
    ∃ l, Sequence (pieces a f) l ∧ duration l = total f := by
  rw [← sum a f]
  exact Sequence.expand _

theorem single {a : Handler v.storage v.engine} (d : a.Safe) (f : Forest v) {l i}
    (u : Sequence (pieces a f) l) (w : Sequence (pieces a f) i) : l = i :=
  Sequence.unique (covered d f) u w

theorem counts {a : Handler v.storage v.engine} (d : a.Safe) (f : Forest v) {l}
    (u : Sequence (pieces a f) l) : duration l = Whole.ticks (forget f) := by
  obtain ⟨i,w,g⟩ := plays a f
  rw [single d f u w,g,total_eq]

end Handler

end
end FastLDMI.CallTree
