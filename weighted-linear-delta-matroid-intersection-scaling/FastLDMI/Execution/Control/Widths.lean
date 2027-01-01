import FastLDMI.Execution.Control.Series
import FastLDMI.Blocking.Pipe.Scalar.Sizes

/-! An observation of the nine dimension powers. The aggregate counts their internal events separately from the 77 surrounding administrative and index operations. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

def widths (g : Curve.Shape) :=
  [g.full,g.half,g.hits,g.room,g.depth,g.slab,g.scan,g.batch,g.pull]

def sizePowers (x : Curve.Schedule) : Calc Curve.Sizes :=
  let g := x.point
  let f := fun d => (powerRun x.base d).value
  ⟨⟨f g.full,f g.half,f g.hits,f g.room,f g.depth,f g.slab,f g.scan,f g.batch,f g.pull⟩,
    series x.base (widths g)⟩

theorem powers_exact (x : Curve.Schedule) :
    (sizePowers x).value = (Curve.dimensions x).value ∧
    (sizePowers x).record.length + 77 = (Curve.dimensions x).cost := by
  constructor
  · simp only [sizePowers,Curve.dimensions,(power_agrees _ _).1]
  simp only [sizePowers,series_cost,widths,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Curve.dimensions]
  omega

theorem widths_le (g : Curve.Shape) : ∀ d ∈ widths g, d ≤ 12*g.granularity := by
  have a := g.ok
  simp [widths,Curve.Shape.full,Curve.Shape.half,Curve.Shape.hits,Curve.Shape.room,
    Curve.Shape.depth,Curve.Shape.slab,Curve.Shape.scan,Curve.Shape.batch,Curve.Shape.pull]
  omega

theorem width_series (x : Curve.Schedule) (p : 0 < x.base) (h : 12*x.point.granularity ≤ b)
    (q : x.base^(12*x.point.granularity) ≤ b) :
    Within b (sizePowers x).record := series_within p h q (widths_le x.point)

end FastLDMI.Steps.Arithmetic
