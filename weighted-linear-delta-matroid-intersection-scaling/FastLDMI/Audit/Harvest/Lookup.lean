import FastLDMI.Audit.Harvest.Search
import FastLDMI.Audit.Harvest.Array
import FastLDMI.Canopy.Lookup

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K] {k : ℕ}

def check (v : Axis V) (M : Fin (k+1) → V → V) (i j : V) (r : Fin (k+1)) :
    Replay (Harvest.Code.check v M i j r) :=
  link (read M r) fun m =>
  link (read m i) fun x =>
  link (read m j) fun y =>
  link (le r.val 0) fun z =>
  link (eqIndex v x y) fun q =>
  link (neg q) fun f =>
  either z f

def locate (v : Axis V) (M : Fin (k+1) → V → V) (i j : V) :
    Replay (Harvest.Code.locate v M i j) := greatest (check v M i j)

def leaf (z : Twig V K) (i j : V) : Replay (Harvest.Code.leaf z i j) :=
  link (micro (K:=K) (.atom .unpack) z) fun a =>
  view a (fun _ => literal 0) (fun b =>
    view b (fun r =>
      link (second r) fun J =>
      cell J i j) (fun _ => literal 0))

def lookup (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) (B : Matrix V V K)
    (r : Fin (k+1)) (i j : V) : Replay (Harvest.Code.lookup v s Y B r i j) :=
  link (reference Y.m) fun m =>
  link (read m i) fun x =>
  link (read m j) fun y =>
  link (eqIndex v x y) fun t =>
  test t (fun _ =>
    link (reference Y.nodes) fun c =>
    link (read c x) fun z =>
    leaf z i j) (fun _ =>
    link (restrict k r.val) fun p =>
    option p (fun _ => cell B i j) (fun a =>
      link (read s a) fun e =>
      link (reference e.low) fun b =>
      link (reference b.B) fun A =>
      cell A i j))

end
end FastLDMI.Audit.HarvestTrace
