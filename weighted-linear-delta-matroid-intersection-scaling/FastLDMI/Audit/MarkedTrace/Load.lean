import FastLDMI.Audit.MarkedTrace.Weights
import FastLDMI.Global.Marked.Store

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

open Tier.Panel

def load (b : Axis I) (α : I → ℤ) (x : Band T I K) : Replay (Marked.load b α x) := by
  refine link (first x) ?_
  intro u
  refine link (second x) ?_
  intro p
  refine link (first p) ?_
  intro G
  refine link (second p) ?_
  intro L
  refine link (reference u.marks) ?_
  intro m
  refine link (reference u.snap) ?_
  intro f
  refine link (reference f.saved) ?_
  intro c
  refine link (reference c.saved) ?_
  intro o
  refine link (reference u.active) ?_
  intro t
  refine link (reference u.price) ?_
  intro r
  refine link (reference f.tree) ?_
  intro X
  refine link (weights b α m) ?_
  intro w
  refine link (sign b o w) ?_
  intro z
  refine link (reference (Chart.mk L t z r)) ?_
  intro S
  refine link (reference (Numeric.Face.mk S o m)) ?_
  intro y
  refine link (pair X G) ?_
  intro q
  exact pair y q

/-- Each retained handle was already assigned into the new record
at the corresponding binding, including the unchanged observation
mask and offset and the new physical state. -/
def writeBack (x : Band T I K) (y : Numeric.Face T I K) (s : Marked.State T I K) :
    Replay (Marked.writeBack x y s) := by
  refine link (first x) ?_
  intro old
  refine link (reference old.snap) ?_
  intro f
  refine link (reference f.saved) ?_
  intro a
  refine link (reference f.bank) ?_
  intro b
  refine link (reference a.visible) ?_
  intro w
  refine link (reference a.offset) ?_
  intro z
  refine link (reference y.chart) ?_
  intro c
  refine link (reference y.origin) ?_
  intro o
  refine link (reference y.marks) ?_
  intro m
  refine link (reference c.live) ?_
  intro u
  refine link (reference c.price) ?_
  intro p
  refine link (reference c.mat) ?_
  intro L
  refine link (first s) ?_
  intro X
  refine link (second s) ?_
  intro G
  refine link (reference (Tier.Record.mk o w z)) ?_
  intro r
  refine link (reference (Tier.Install.Snapshot.mk r b X)) ?_
  intro v
  refine link (reference (Memory.mk u p m v)) ?_
  intro k
  refine link (pair G L) ?_
  intro t
  exact pair k t

def pay (v : Axis (Axes T I)) (S : Chart T I K) : Replay (Marked.pay v S) :=
  link (reference S.fee) fun f =>
  tab v fun i => view i (fun _ => literal (0:ℤ)) fun j =>
    view j (read f) (read f)

end
end FastLDMI.Audit.MarkedTrace
