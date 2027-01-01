import FastLDMI.Audit.Harvest.Names
import FastLDMI.Canopy.Price

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {T I W K : Type} {k : ℕ} (r : Axis I) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) (q : Axes T I → ℤ)

def value (x : Axes W I) : Replay (Harvest.Code.value d s q x) :=
  view x (fun h =>
    link (reference d.decode) fun a =>
    link (read a h) fun b =>
    option b (fun _ => literal 0) fun j =>
      link (read s j) fun e =>
      link (reference e.hub) fun v =>
      link (reference e.low) fun f =>
      link (reference f.q) fun m =>
      link (reference e.len) fun l =>
      link (read m v) fun w =>
      add w l) (fun i =>
        link (retag (inr i : Axes T I)) fun t =>
        read q t)

def sites (p : Axes T I → Fin (k+1)) : Replay (Harvest.Code.sites r d q p) :=
  tab r fun i =>
    link (retag (inl i : I ⊕ I)) fun j =>
    link (retag (inr j : Axes T I)) fun t =>
    link (read p t) fun a =>
    resolve d q t a

end
end FastLDMI.Audit.HarvestTrace
