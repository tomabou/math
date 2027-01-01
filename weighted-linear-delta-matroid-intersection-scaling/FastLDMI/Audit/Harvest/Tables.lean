import FastLDMI.Audit.Harvest.Array
import FastLDMI.Canopy.Tables

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {T I W K : Type} [DecidableEq W] [DecidableEq I] [Field K] {k : ℕ}

def ownerAt (d : Slot W k) (s : Fin k → Event (Axes T I) K) (x : Axes W I) :
    Replay (Harvest.Code.ownerAt d s x) :=
  view x (fun h =>
    link (reference d.decode) fun dec =>
    link (read dec h) fun b =>
    option b (fun _ => literal none) (fun a =>
      link (read s a) fun e =>
      link (reference e.hub) fun j =>
      view j (fun _ => literal none) (fun i => retag (some i)))) (fun i => retag (some i))

def checkPtr (u : Axis (Axes W I)) (A : Harvest.Code.Cache W I k) (r : Fin (k+1))
    (i : I ⊕ I) (x : Axes W I) : Replay (Harvest.Code.checkPtr u A r i x) :=
  link (read A r) fun m =>
  link (read m i) fun j =>
  eqIndex u j x

def factor (u : Axis (Axes W I)) (d : Slot W k) (s : Fin k → Event (Axes T I) K)
    (A : Harvest.Code.Cache W I k) (h : W) (x : Axes W I) :
    Replay (Harvest.Code.factor u d s A h x) :=
  link (reference d.decode) fun dec =>
  link (read dec h) fun e =>
  option e (fun _ => literal 0) fun a =>
    link (ownerAt d s x) fun o =>
    option o (fun _ => literal 0) fun i =>
      link (checkPtr u A a.castSucc i x) fun b =>
      test b (fun _ =>
        link (read s a) fun c =>
        link (reference c.row) fun f =>
        link (retag (inr i : Axes T I)) fun z =>
        read f z) (fun _ => literal 0)

def factors (z : Axis W) (u : Axis (Axes W I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) (A : Harvest.Code.Cache W I k) :
    Replay (Harvest.Code.factors z u d s A) :=
  tab z fun h => tab u (factor u d s A h)

end
end FastLDMI.Audit.HarvestTrace
