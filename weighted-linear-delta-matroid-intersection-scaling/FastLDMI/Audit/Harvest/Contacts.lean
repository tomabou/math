import FastLDMI.Audit.Harvest.Tables
import FastLDMI.Audit.Harvest.Lookup
import FastLDMI.Canopy.Contacts

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {T I W K : Type} [DecidableEq T] [DecidableEq W] [DecidableEq I]
    [Field K] [DecidableEq K] {k : ℕ} (v : Axis (Axes T I)) (u : Axis (Axes W I))
    (d : Slot W k) (s : Fin k → Event (Axes T I) K) (M : Fin (k+1) → Axes T I → Axes T I)
    (A : Harvest.Code.Cache W I k) (Y : Stripe (Axes T I) K)
    (B : Matrix (Axes T I) (Axes T I) K)

def fetch (x y : Axes W I) (i j : I ⊕ I) :
    Replay (Harvest.Code.fetch v u s M A Y B x y i j) :=
  link (retag (inr i : Axes T I)) fun a =>
  link (retag (inr j : Axes T I)) fun b =>
  link (locate v M a b) fun r =>
  link (checkPtr u A r i x) fun p =>
  link (checkPtr u A r j y) fun q =>
  link (both p q) fun yes =>
  test yes (fun _ => lookup v s Y B r a b) (fun _ => literal 0)

def entry (x y : Axes W I) : Replay (Harvest.Code.entry v u d s M A Y B x y) :=
  link (ownerAt d s x) fun a =>
  link (ownerAt d s y) fun b =>
  option a (fun _ => literal 0) fun i =>
    option b (fun _ => literal 0) fun j => fetch v u s M A Y B x y i j

def contacts : Replay (Harvest.Code.contacts v u d s M A Y B) :=
  tab u fun x => tab u (entry v u d s M A Y B x)

end
end FastLDMI.Audit.HarvestTrace
