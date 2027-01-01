import FastLDMI.Audit.Harvest.Array
import FastLDMI.Canopy.Vertex

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {W : Type} [DecidableEq W] {k : ℕ} (z : Axis W) (g : Diagram W k)

def edge (e : W) : Replay (Harvest.Code.edge z g e) :=
  link (reference g.d) fun d =>
  link (reference d.decode) fun t =>
  link (read t e) fun o =>
  option o (fun _ => link (reference d.odd) fun a => eqIndex z e a) (fun _ => literal true)

def edgeSet : Replay (Harvest.Code.edgeSet z g) :=
  mask z (edge z g)

def vertex (a : Finset W) (x : W) : Replay (Harvest.Code.vertex z g a x) :=
  link (reference g.d) fun d =>
  link (reference d.even) fun e =>
  link (eqIndex z x e) fun u =>
  link (bit a x) fun w =>
  either u w

def vertices (a : Finset W) : Replay (Harvest.Code.vertices z g a) :=
  mask z (vertex z g a)

def source (e : W) : Replay (Harvest.Code.source g e) :=
  link (reference g.d) fun d =>
  link (reference d.decode) fun t =>
  link (read t e) fun o =>
  option o (fun _ => reference d.even) (fun j =>
    link (reference g.parent) fun p =>
    read p j)

def target (a : Finset W) (e : W) : Replay (Harvest.Code.target g a e) :=
  link (bit a e) fun b =>
  test b (fun _ => reference e) fun _ =>
    link (reference g.d) fun d =>
    reference d.even

def length (e : W) : Replay (Harvest.Code.length z g e) :=
  link (reference g.d) fun d =>
  link (reference d.decode) fun t =>
  link (read t e) fun o =>
  option o (fun _ =>
    link (reference d.odd) fun r =>
    link (eqIndex z e r) fun yes =>
    test yes (fun _ => literal 1) (fun _ => literal 0)) (fun j =>
    link (reference g.len) fun l =>
    read l j)

def position (p q : W → W) : Replay (Harvest.Code.position z p q) :=
  tab (z.sum z) fun i =>
    view i (read p) (read q)

end
end FastLDMI.Audit.HarvestTrace
