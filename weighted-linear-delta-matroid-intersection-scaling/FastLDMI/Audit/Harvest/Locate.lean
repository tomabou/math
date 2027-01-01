import FastLDMI.Audit.Harvest.Roll
import FastLDMI.Unroll.Locate

namespace FastLDMI.Audit.HarvestTrace
open LDMI Arbor Unroll Redo
noncomputable section

variable {V K : Type} [DecidableEq V] {k : ℕ}

def candidate (s : Fin k → Event V K) (t : ℕ) (i : V) (a : Fin k) :
    Replay (Number.candidate s t i a) :=
  link (read s a) fun y =>
  link (reference y.scope) fun c =>
  link (bit c i) fun b =>
  link (le t a.val) fun u =>
  test b (fun _ => test u (fun _ => retag a.castSucc) (fun _ => reference (Fin.last k)))
    (fun _ => reference (Fin.last k))

def earlier (x y : Fin (k+1)) : Replay (Number.lower x y) :=
  link (le x.val y.val) fun b =>
  test b (fun _ => reference x) (fun _ => reference y)

def find (s : Fin k → Event V K) (t : ℕ) (i : V) :
    Replay (Number.find s t i) :=
  roll (Redo.slots k).indices (candidate s t i) (Fin.last k) earlier

def compute (d : Axis V) (s : Fin k → Event V K) :
    Replay (Number.compute d s) :=
  link (tab d (find s 0)) fun u =>
  link (tab (Redo.slots k) fun a =>
    link (read s a) fun x =>
    link (reference x.hub) fun i =>
    link (plus a.val 1) fun t =>
    find s t i) fun p =>
  pair u p

end
end FastLDMI.Audit.HarvestTrace
