import FastLDMI.Audit.Harvest.History
import FastLDMI.Canopy.Track

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {T I W K V : Type} [DecidableEq T] [DecidableEq I] [DecidableEq V] {k : ℕ}

def writeGroups (v : Axis V) (s : Fin k → Event V K) (a : Fin k) (b : V → V) :
    Replay (Harvest.Code.writeGroups v s a b) :=
  link (read s a) fun e =>
  link (reference e.scope) fun c =>
  link (reference e.hub) fun i =>
  tab v fun j =>
    link (bit c j) fun u =>
    test u (fun _ => reference i) (fun _ => read b j)

def allGroups (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) :
    Replay (Harvest.Code.allGroups v s Y) :=
  link (reference Y.m) fun b =>
  history b (writeGroups v s)

def writePtr (v : Axis (Axes T I)) (u : Axis (I ⊕ I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) (a : Fin k) (b : I ⊕ I → Axes W I) :
    Replay (Harvest.Code.writePtr v u d s a b) :=
  link (read s a) fun e =>
  link (reference e.hub) fun i =>
  link (reference d.key) fun keys =>
  link (read keys a) fun h =>
  tab u fun j =>
    link (retag (inr j : Axes T I)) fun x =>
    link (eqIndex v x i) fun l =>
    test l (fun _ => retag (inl h)) (fun _ => read b j)

def allPtrs (v : Axis (Axes T I)) (u : Axis (I ⊕ I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) :
    Replay (Harvest.Code.allPtrs v u d s) :=
  link (tab u fun i => retag (inr i : Axes W I)) fun y =>
  history y (writePtr v u d s)

end
end FastLDMI.Audit.HarvestTrace
