import FastLDMI.Audit.Harvest.Contacts
import FastLDMI.Audit.Harvest.Track
import FastLDMI.Audit.Harvest.Locate
import FastLDMI.Audit.Harvest.Diagram
import FastLDMI.Audit.Harvest.Build
import FastLDMI.Audit.Harvest.Price
import FastLDMI.Canopy.Export

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {T I W K : Type} [DecidableEq T] [DecidableEq W] [DecidableEq I]
    [Field K] [DecidableEq K] {k : ℕ}

def expand (v : Axis (Axes T I)) (r : Axis I) (z : Axis W)
    (u : Axis (Axes W I)) (d : Slot W k) (s : Fin k → Event (Axes T I) K)
    (Y : Stripe (Axes T I) K) (q : Axes T I → ℤ) (B : Matrix (Axes T I) (Axes T I) K) :
    Replay (Harvest.Code.expand v r z u d s Y q B) :=
  link (compute v s) fun j =>
  link (first j) fun l =>
  link (second j) fun p =>
  link (construct d s q p) fun g =>
  link (build z g) fun o =>
  link (sites r d q l) fun b =>
  link (allPtrs v (r.sum r) d s) fun a =>
  link (allGroups v s Y) fun m =>
  link (contacts v u d s m a Y B) fun C =>
  link (factors z u d s a) fun F =>
  link (reference Y.q) fun y =>
  link (tab u (value d s y)) fun prices =>
  link (reference o) fun _ =>
  link (reference b) fun _ =>
  link (reference C) fun _ =>
  link (reference F) fun _ =>
  reference (Canopy.mk o b C F prices)

end
end FastLDMI.Audit.HarvestTrace
