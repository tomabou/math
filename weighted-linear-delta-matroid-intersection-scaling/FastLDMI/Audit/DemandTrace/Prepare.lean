import FastLDMI.Audit.DemandTrace.Bind
import FastLDMI.Audit.DemandTrace.Read
import FastLDMI.Audit.DemandTrace.Take

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Device T I K n)

/-- Only the static plan remains as a compound call. Both projections
of the returned plan are performed before the matrix and directory reads. -/
def execute (X : Store (Axes T I) K) (x : Cache.Dock T I K n) :
    Report c (c.rig.execute (fun q => Cache.readout q c.rig.src X x)) := by
  refine chain (plan c) ?_
  intro z
  refine after (first z) ?_
  intro d
  refine after (second z) ?_
  intro t
  exact localStep c (readout (c.rig.machine d t) c.rig.src X x)

def present (X : Store (Axes T I) K) (x : Cache.Dock T I K n)
    (rest : Finset T × ℕ × ℕ) : Report c (c.rig.present X x rest) := by
  refine chain (execute c X x) ?_
  intro z
  refine after (first z) ?_
  intro B
  refine after (second z) ?_
  intro o
  refine after (pair o rest) ?_
  intro b
  refine after (pair B b) ?_
  intro h
  exact localStep c (pair X h)

def inspect (z : Cache.Rig.Request T I K) : Report c (c.rig.prepare z) := by
  refine after (first z) ?_
  intro X
  refine after (second z) ?_
  intro a
  refine after (first a) ?_
  intro C
  refine after (second a) ?_
  intro rest
  refine after (take n C) ?_
  intro b
  refine choose b (fun _ => localStep c (literal none)) ?_
  intro x
  refine chain (present c X x rest) ?_
  intro p
  exact localStep c (retag (some p))

def prepare (z : Cache.Rig.Request T I K) : Run T I K (Option (Cache.Rig.Exposed T I K)) :=
  (inspect c z).run

theorem prepare_exact (z : Cache.Rig.Request T I K) :
    Exact c (prepare c z) (c.rig.prepare z) :=
  (inspect c z).ok

end
end FastLDMI.Audit.DemandTrace
