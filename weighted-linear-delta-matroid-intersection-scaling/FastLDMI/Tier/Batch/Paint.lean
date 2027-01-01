import FastLDMI.Tier.Batch.Table

/-!
# Scattering the updated fronts

New packets use a common set of arrays. Pointers to those arrays are
written alongside the references to the unchanged parts of each saved front.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}


variable {z : Shared V K}

def copyDisk (z : Shared V K) (w : Disk V K) : Pulse (Disk V K) := do
  let i ← ref w.initial
  let a ← ref w.first
  let l ← ref w.length
  let r ← ref w.row
  let b ← ref w.low
  let q ← ref z.base
  let L ← ref z.linear
  let W ← ref z.skew
  let t ← ref z.history
  ref (Disk.mk i a l r b q L W t)

def entry (z : Shared V K) (v : Frame V K) (_ _ : V) : Pulse (Option (Disk V K)) := do
  let w ← ref v.disk
  let p ← copyDisk z w
  putSome p

def leaf (L : Matrix V V K) (v : Frame V K) (_ k : V) : Pulse (Twig V K) := do
  let n ← ref v.length
  let r ← read L k
  let w ← ref v.disk
  let z ← ref w.low
  let b ← ref z.toBed
  let c ← ref z.nodes
  ref (.fork n r b c)

def paint (d : Axis V) (x : Deck V K) (F : Draft V K) (z : Shared V K)
    (L : Matrix V V K) : Pulse (Bin V K × (V → Twig V K)) := do
  let u ← tab d fun i => atAxis x F i none (fun _ _ k => putSome k)
  let r ← tab d fun i => atAxis x F i none (entry z)
  let y ← tab d fun i => atAxis x F i .empty (fun v _ _ => ref v.under)
  let u' ← ref u
  let r' ← ref r
  let y' ← ref y
  let Y ← ref (Bin.record u' r' y')
  let t ← tab d fun i => atAxis x F i .point (leaf L)
  join Y t

omit [Field K] [DecidableEq V] in
theorem copyDisk_val (z : Shared V K) (w : Disk V K) :
    (copyDisk z w).val = z.repack w := by rfl

omit [Field K] [DecidableEq V] in
theorem entry_time (z : Shared V K) (v : Frame V K) (h k : V) :
    (entry z v h k).time ≤ 32 := by
  simp only [entry,copyDisk,putSome,bind_time,ref_time]; decide

omit [Field K] [DecidableEq V] in
theorem leaf_time (L : Matrix V V K) (v : Frame V K) (h k : V) :
    (leaf L v h k).time ≤ 24 := by
  simp only [leaf,bind_time,ref_time,Pulse.read]; decide

omit [Field K] [DecidableEq V] in
theorem paint_time (d : Axis V) (x : Deck V K) (F : Draft V K) (z : Shared V K)
    (L : Matrix V V K) : (paint d x F z L).time ≤ 256*(d.len+1) := by
  have u := tab_le d fun i => atAxis_time x F i none (n:=3)
    (run := fun _ _ k => putSome k) (fun _ _ _ => le_rfl)
  have r := tab_le d fun i => atAxis_time x F i none (entry_time z)
  have y := tab_le d fun i => atAxis_time x F i .empty (n:=1)
    (run := fun v _ _ => ref v.under) (fun _ _ _ => le_rfl)
  have t := tab_le d fun i => atAxis_time x F i .point (leaf_time L)
  simp only [paint,bind_time,ref_time,Pulse.join]
  omega

end
end FastLDMI.Tier.Batch
