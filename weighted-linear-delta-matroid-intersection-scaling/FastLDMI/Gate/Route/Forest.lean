import FastLDMI.Gate.Route.Backend

/-! # A single transformed call tree, preserving both projections -/

namespace FastLDMI.Gate.Route
open CallTree Numeric Numeric.Entry Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {n x y : ℕ} {v : Backend n x y K}
    {F : Operation (Fin (Entry.Code.width v.m (labels n x y))) (Fin v.m) v.state}

variable (h : Widen v.engine F)

def frame : Expanded v → Expanded (replace v F)
  | .reduction e => .reduction e
  | .scaling o => .scaling o
  | .first x d => .first x (h.child d)
  | .next x d => .next x (h.child d)

def ground : Bottom v → Bottom (replace v F)
  | .reduction e => .reduction e
  | .scaling o => .scaling o
  | .nested l => .nested (h.leaf l)

theorem flatten (a : Expanded v) :
    collapse (frame h a) = (lifts h).event (collapse a) := by
  cases a with
  | reduction | scaling => rfl
  | first x d =>
    simp only [frame,collapse,Extends.event,Extends.block,h.reply,h.time]
  | next x d =>
    simp only [frame,collapse,Extends.event,Extends.block,h.reply,h.time]

theorem bottom (a : Expanded v) : bottoms (frame h a) = (bottoms a).map (ground h) := by
  cases a with
  | reduction | scaling => rfl
  | first | next =>
    simp only [frame,bottoms,h.child_log,List.map_map]
    rfl

def forest (f : Forest v) : Forest (replace v F) := f.map (frame h)

theorem erase (f : Forest v) :
    CallTree.forget (forest h f) = (CallTree.forget f).map (lifts h).event := by
  simp only [forest,CallTree.forget,List.map_map,Function.comp_def,flatten]

theorem time (f : Forest v) : total (forest h f) = total f := by
  rw [total_eq,total_eq,erase,(lifts h).ticks]

theorem issued (f : Forest v) : leaves (forest h f) = (leaves f).map (ground h) := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    change bottoms (frame h a) ++ leaves (forest h f) =
      (bottoms a ++ leaves f).map (ground h)
    rw [ih,bottom,List.map_append]

theorem outer [DecidableEq K] {J : IntegerInput n x y K} {s : LDMI.Result n x y}
    {f : Forest v} (a : Whole.outer v J s (CallTree.forget f)) :
    Whole.outer (replace v F) J s (CallTree.forget (forest h f)) := by
  rw [erase]
  exact execute h a

end

end FastLDMI.Gate.Route
