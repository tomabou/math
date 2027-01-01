import FastLDMI.Audit.Harvest.Expand
import FastLDMI.Audit.Harvest.Tape
import FastLDMI.Audit.Harvest.Vector
import FastLDMI.Canopy.Main

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]
    {k : ℕ} (v : Axis (Axes T I)) (r : Axis I)

def release (s : Fin k → Event (Axes T I) K) (Y : Stripe (Axes T I) K)
    (X : Store (Axes T I) K) (m : ℕ) : Replay (Harvest.Code.release v r s Y X m) := by
  unfold Harvest.Code.release
  exact branch (P:=k+2≤m) (link (plus k 2) fun a => le a m) (fun h =>
    link (numbering h) fun d =>
    link (reference X.toBed) fun b =>
    link (reference b.q) fun q =>
    link (reference b.B) fun B =>
    link (expand v r (Redo.slots m) ((Redo.slots m).sum (r.sum r)) d s Y q B) fun y =>
    retag (some y)) (fun _ => literal none)

def issue (X : Store (Axes T I) K) (m : ℕ)
    (t : Stripe (Axes T I) K × List (Event (Axes T I) K)) : Replay (Harvest.Code.issue v r X m t) :=
  link (first t) fun z =>
  link (second t) fun l =>
  vector l (f:=fun _ s => Harvest.Code.release v r s z X m) (fun _ s => release v r s z X m)

def run (m : ℕ) (X : Store (Axes T I) K) : Replay (Harvest.Code.run v r m X) :=
  link (unroll v X) (issue v r X m)

end
end FastLDMI.Audit.HarvestTrace
