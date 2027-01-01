import FastLDMI.Audit.MarkedTrace.Forward
import FastLDMI.Global.Marked.Mark

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

def observe (b : Axis I) (s : I → Mark) (o : Finset I) : Replay (Marked.observe b s o) :=
  link (mask b fun _ => literal true) fun D =>
  revise b s D o

def raiseAll (b : Axis I) (w : I → ℤ) : Replay (Marked.raiseAll b w) :=
  tab b fun i =>
    link (read w i) fun z =>
    add z 4

def refresh (b : Axis I) (y : Numeric.Face T I K) : Replay (Marked.watch b y) := by
  refine link (reference y.marks) ?_
  intro s
  refine link (reference y.origin) ?_
  intro o
  refine link (reference y.chart) ?_
  intro c
  refine link (reference c.mat) ?_
  intro L
  refine link (reference c.live) ?_
  intro u
  refine link (reference c.price) ?_
  intro p
  refine link (reference c.fee) ?_
  intro w
  refine link (observe b s o) ?_
  intro a
  refine link (raiseAll b w) ?_
  intro v
  refine link (reference (Chart.mk L u v p)) ?_
  intro d
  exact reference (Numeric.Face.mk d o a)

def change (a : Axis T) (b : Axis I) (L : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (y : Numeric.Face T I K) :
    Replay (Marked.change a b L t d y) := by
  refine link (reference y.marks) ?_
  intro s
  refine link (reference y.origin) ?_
  intro o
  refine link (reference y.chart) ?_
  intro c
  refine link (update a b c L t d) ?_
  intro v
  refine link (delta b o d) ?_
  intro r
  refine link (observe b s r) ?_
  intro u
  exact reference (Numeric.Face.mk v r u)

end
end FastLDMI.Audit.MarkedTrace
