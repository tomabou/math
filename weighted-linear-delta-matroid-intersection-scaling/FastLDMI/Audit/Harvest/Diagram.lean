import FastLDMI.Audit.Harvest.Names
import FastLDMI.Canopy.Diagram

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {V W K : Type} [DecidableEq V] [Field K] {k : ℕ}

def construct (d : Slot W k) (s : Fin k → Event V K) (q : V → ℤ)
    (ps : Fin k → Fin (k+1)) : Replay (Harvest.Code.construct d s q ps) :=
  link (tab (Redo.slots k) fun a =>
    link (read s a) fun e =>
    link (reference e.hub) fun i =>
    link (read ps a) fun b =>
    resolve d q i b) fun p =>
  link (tab (Redo.slots k) fun a =>
    link (read s a) fun e =>
    link (reference e.scope) fun c =>
    tab (Redo.slots k) fun j =>
      link (read s j) fun f =>
      link (reference f.hub) fun i =>
      link (le j.val a.val) fun l =>
      link (bit c i) fun v =>
      both l v) fun b =>
  link (tab (Redo.slots k) fun a =>
    link (read s a) fun e =>
    link (reference e.hub) fun i =>
    link (read q i) fun y =>
    parity y) fun r =>
  link (tab (Redo.slots k) fun a =>
    link (read s a) fun e =>
    link (reference e.len) fun x =>
    toNat x) fun l =>
  link (reference d) fun _ =>
  link (reference p) fun _ =>
  link (reference b) fun _ =>
  link (reference r) fun _ =>
  reference (Diagram.mk d p b r l)

end
end FastLDMI.Audit.HarvestTrace
