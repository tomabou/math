import FastLDMI.Audit.MarkedTrace.Load
import FastLDMI.Audit.MarkedTrace.Observe
import FastLDMI.Audit.MarkedTrace.Select

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

/-- The shared code of the two state transitions. It takes a scalar
instruction replay and a typed implementation of the one physical
request. The two actual instantiations below make exactly one call. -/
def execute (α : I → ℤ) (f : Marked.Job T I K) (o : Marked.Instruction T I K)
    (job : ∀ X G L u k m, Report c (f X G L u k m)) (act : ∀ y, Replay (o y))
    (x : Band T I K) : Report c (Marked.execute c.axes c.pairs α f o x) := by
  refine after (load c.pairs α x) ?_
  intro p
  refine after (first p) ?_
  intro y
  refine after (second p) ?_
  intro s
  refine after (first s) ?_
  intro X
  refine after (second s) ?_
  intro G
  refine after (reference y.chart) ?_
  intro C
  refine after (reference C.mat) ?_
  intro L
  refine after (reference C.live) ?_
  intro u
  refine after (act y) ?_
  intro z
  refine after (reference z.chart) ?_
  intro D
  refine after (pay c.axes C) ?_
  intro k
  refine after (pay c.axes D) ?_
  intro m
  refine chain (job X G L u k m) ?_
  intro a
  exact localStep c (writeBack x z a)

def monitor (α : I → ℤ) (x : Band T I K) :
    Report c (Marked.execute c.axes c.pairs α c.positive.watch (Marked.watch c.pairs) x) :=
  execute c α c.positive.watch (Marked.watch c.pairs)
    (fun X G L u k m => invoke c (.watch X G L u k m)) (refresh c.pairs) x

def exchangeAt (α : I → ℤ) (x : Band T I K) (L : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    Report c (Marked.execute c.axes c.pairs α (Marked.move c.positive L t d)
      (Marked.change c.terminals c.pairs L t d) x) :=
  execute c α (Marked.move c.positive L t d) (Marked.change c.terminals c.pairs L t d)
    (fun X G B u k m => invoke c (.exchange X G B u k L t d m))
    (change c.terminals c.pairs L t d) x

end
end FastLDMI.Audit.MarkedTrace
