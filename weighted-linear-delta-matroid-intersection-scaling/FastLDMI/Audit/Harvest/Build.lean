import FastLDMI.Audit.Harvest.Vertex
import FastLDMI.Audit.Harvest.Color
import FastLDMI.Canopy.Build

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {W : Type} [DecidableEq W] {k : ℕ} (z : Axis W) (g : Diagram W k)

def build : Replay (Harvest.Code.build z g) :=
  link (edgeSet z g) fun a =>
  link (vertices z g a) fun r =>
  link (tab z (source g)) fun p =>
  link (tab z (target g a)) fun q =>
  link (position z p q) fun o =>
  link (tab z (length z g)) fun l =>
  link (sides z g) fun b =>
  link (tab z (shade z a b)) fun c =>
  link (reference a) fun _ =>
  link (reference r) fun _ =>
  link (reference p) fun _ =>
  link (reference q) fun _ =>
  link (reference o) fun _ =>
  link (reference l) fun _ =>
  link (reference b) fun _ =>
  reference (Tree.mk r a p q c b o l)

end
end FastLDMI.Audit.HarvestTrace
