import FastLDMI.Execution.Control.SizeTable
import FastLDMI.Window.Convoy.Program

/-! Specialization to the lower controller installed by the integer program. Any physical sizes response suffices, without assumptions on previously stored scratch entries. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

open Tier.Emit Global Numeric.Entry Numeric.Entry.Code Numeric.Dispatch

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3600

theorem selection_on_pages {K : Type} [Field K] [DecidableEq K] (g : MM.Kernels)
    (P : Program) {d : Label m i} (w : Geometry m i n u d)
    (s : Numeric.Dynamic.Margin.Settings) (e : Equipment m i K)
    (a : e.lower = Gliding.Convoy.program g K m i n u d w) :
    let E := Raw.machine (P.controller w s e)
    ∀ (x : ChartNode m i (Raw.Page m i K)) (v : Raw.Page m i K) (k : ℕ),
      E.call x .sizes v k →
      Safe (8*(n+1)^2) (Prog.selection (width m i) m)
        (x.tree,E.live ⟨x.tree,v⟩,E.data.M,E.views.size v) := by
  let p := P.controller w s e
  have meter : p.motion.sizes =
      Gliding.Stations.sizes (ordinal m) (both m i) (ordinal (width m i)) d.M := by
    change e.lower.sizes = _
    rw [a]
    rfl
  intro E x v k h
  have a := stored_sizes p meter x v h
  apply selection_quadratic _ _ _ _ w.capacity w.terms
  · exact (Nat.le_self_pow (by decide : 2 ≠ 0) d.M).trans w.size.height
  · exact fun i => (a i).trans ((Nat.le_add_right _ 2).trans w.room_axis)

end FastLDMI.Steps.Arithmetic
