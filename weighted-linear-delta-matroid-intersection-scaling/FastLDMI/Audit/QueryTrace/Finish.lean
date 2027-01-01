import FastLDMI.Global.Finder.Answer
import FastLDMI.Audit.Harvest.Roll

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

open Sum

def gain (tt : Axis T) (t : Finset T) : Replay (EmitWire.gain tt t) :=
  link (countOn tt t (fun _ => literal true)) fun n =>
  link (natural n) fun z =>
  link (half z) fun m =>
  toNat m

def unpack (ii : Axis I) (w : Finset (Axes T I)) : Replay (EmitWire.unpack ii w) :=
  mask ii fun i =>
    link (retag (inl i : I ⊕ I)) fun z =>
    link (retag (inr z : Axes T I)) fun a =>
    bit w a

def finish (tt : Axis T) (ii : Axis I) (t : Finset T) (w : Finset (Axes T I)) :
    Replay (EmitWire.finish tt ii t w) :=
  link (gain tt t) fun z =>
  link (unpack ii w) fun d =>
  link (pair d z) fun y =>
  pair t y

end
end FastLDMI.Audit.QueryTrace
