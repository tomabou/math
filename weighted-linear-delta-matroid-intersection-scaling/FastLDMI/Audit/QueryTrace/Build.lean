import FastLDMI.Audit.QueryTrace.Slot

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

def guide (v : Axis V) (s : Slots V) : Replay (EmitWire.guide v s) :=
  link (tab v (level s)) fun z =>
  pair s.hub z

variable (tt : Axis T) (ll : Axis (Axes T I)) (s : Slots (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K)

def grid : Replay (EmitWire.grid tt ll s B) :=
  link (tab (Emit.axis tt ll) (fun i => tab (Emit.axis tt ll) (probe ll s B i))) fun g =>
  reference (Matrix.of g)

def install : Replay (EmitWire.install tt ll s B) := by
  refine link (guide ll s) ?_
  intro z
  refine link (grid tt ll s B) ?_
  intro g
  refine link (pair z g) ?_
  intro a
  exact micro (Emit.write tt ll ll K) a

def tips (K : Type) [Field K] [DecidableEq K] (d : Finset (Axes T I)) :
    Replay (EmitWire.tips ll s K d) := by
  refine link (guide ll s) ?_
  intro z
  refine link (pair z d) ?_
  intro a
  exact micro (Emit.select K ll ll) a

end
end FastLDMI.Audit.QueryTrace
