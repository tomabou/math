import FastLDMI.Global.Finder.Link
import FastLDMI.Audit.Harvest.Array

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

open Sum

def level (s : Slots V) (i : V) : Replay (EmitWire.level s i) :=
  link (bit s.usable i) fun p =>
  test p (fun _ => link (read s.height i) (fun h => minus h 1)) (fun _ => literal 0)

def useSlot (v : Axis V) (s : Slots V) (i : V) : Replay (EmitWire.useSlot v s i) :=
  link (bit s.usable i) fun p =>
  link (read s.hub i) fun h =>
  link (eqIndex v i h) fun q =>
  link (neg q) fun n =>
  both p n

variable (ll : Axis (Axes T I)) (s : Slots (Axes T I))

def slot (a : Axes T (Axes T I)) : Replay (EmitWire.slot ll s a) :=
  view a
    (fun i => link (retag (inl i : Axes T I)) fun t =>
      link (read s.hub t) fun h => pair true h)
    fun d => view d
      (fun i => link (read s.hub i) (fun h => pair true h))
      (fun i => link (useSlot ll s i) (fun y => pair y i))

/-- The actual cell access is recorded only if both slot tests succeed. -/
def probe (B : Matrix (Axes T I) (Axes T I) K) (a b : Axes T (Axes T I)) :
    Replay (EmitWire.probe ll s B a b) := by
  refine link (slot ll s a) ?_
  intro x
  refine link (slot ll s b) ?_
  intro y
  refine link (first x) ?_
  intro p
  refine link (first y) ?_
  intro q
  refine link (second x) ?_
  intro i
  refine link (second y) ?_
  intro j
  exact test p (fun _ => test q (fun _ => cell B i j) (fun _ => literal 0))
    (fun _ => literal 0)

end
end FastLDMI.Audit.QueryTrace
