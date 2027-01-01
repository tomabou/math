import FastLDMI.Execution.Surface.Return
import FastLDMI.Audit.CallTree.Fragments

/-! # The complete reduction and digit word for a forest of invocations -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

open Envelope Reduction Reduction.Physical
namespace Handler
variable {K : Type} [Field K] {n x y : ℕ} {v : Backend n x y K}

theorem bottom_summary (a : Handler v.storage v.engine) (e : Expanded v) :
    ((bottoms e).map (bottom a)).flatMap Fragment.outlineOf =
      summary (collapse e) := by
  cases e with
  | reduction | scaling => rfl
  | first x d | next x d =>
    rw [bottoms,List.map_map,List.flatMap_map]
    exact a.child_summary d

theorem forest_summary (a : Handler v.storage v.engine) (f : Forest v) :
    (pieces a f).flatMap Fragment.outlineOf = (forget f).flatMap summary := by
  induction f with
  | nil => rfl
  | cons e f ih =>
    change ((bottoms e ++ leaves f).map (bottom a)).flatMap Fragment.outlineOf =
      (collapse e :: forget f).flatMap summary
    rw [List.map_append,List.flatMap_append,List.flatMap_cons,bottom_summary]
    exact congrArg (summary (collapse e) ++ ·) ih

theorem summary_eq (a : Handler v.storage v.engine) (f : Forest v)
    {l : List Piece} (r : Sequence (pieces a f) l) :
    outline l = (forget f).flatMap summary :=
  r.outline_eq.trans (a.forest_summary f)

end Handler

end
end FastLDMI.CallTree

