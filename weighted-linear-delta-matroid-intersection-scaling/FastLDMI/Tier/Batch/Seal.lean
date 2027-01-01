import FastLDMI.Tier.Batch.Stored
import FastLDMI.Tier.Batch.Paint
import FastLDMI.Tier.Batch.Check

/-!
# One batched seal

All components use the same precomputed identity rows, and share the
new linear and skew matrices. These matrices need only agree inside
their own components.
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

def putPackets (d : Axis V) (x : Deck V K) (F : Draft V K) (z : Shared V K) :
    Pulse (Bin V K × (V → Twig V K)) := do
  let L ← fill d d (identityCell K d)
  paint d x F z L

theorem putPackets_time (d : Axis V) (x : Deck V K) (F : Draft V K) (z : Shared V K) :
    (putPackets d x F z).time ≤ 512*(d.len+1)^2 := by
  have a := fill_time d d (identityCell_time K d)
  have b := paint_time d x F z (fill d d (identityCell K d)).val
  rw [putPackets,bind_time]
  nlinarith

theorem putPackets_owner (d : Axis V) (p : x.part h i) (u : F h = some v) :
    (putPackets d x F z).val.1.owner i = some (x.next h) := by
  change (atAxis x F i none (fun _ _ k => putSome k)).val = _
  rw [atAxis_val _ _ p u]
  rfl

theorem putPackets_none (d : Axis V) (p : x.part h i) (u : F h = none) :
    (putPackets d x F z).val.1.owner i = none := by
  change (atAxis x F i none (fun _ _ k => putSome k)).val = _
  simp only [atAxis,bind_val,ref_val,Pulse.read,show x.group i = h from p,u]
  rfl

theorem putPackets_read (d : Axis V) (p : x.part h (x.next h)) (u : F h = some v) :
    (putPackets d x F z).val.1.read (x.next h) = some (z.repack v.disk) := by
  change (atAxis x F (x.next h) none (entry z)).val = _
  rw [atAxis_val _ _ p u]
  rfl

theorem putPackets_under (d : Axis V) (p : x.part h (x.next h)) (u : F h = some v) :
    (putPackets d x F z).val.1.under (x.next h) = v.under := by
  change (atAxis x F (x.next h) .empty (fun v _ _ => ref v.under)).val = _
  rw [atAxis_val _ _ p u]
  rfl

theorem putPackets_node (d : Axis V) (p : x.part h (x.next h)) (u : F h = some v) :
    (putPackets d x F z).val.2 (x.next h) =
      .fork v.length (Star.unitVec K (x.next h)) v.disk.low.toBed v.disk.low.nodes := by
  change (atAxis x F (x.next h) .point (leaf (fill d d (identityCell K d)).val)).val = _
  rw [atAxis_val _ _ p u]
  have e : (fill d d (identityCell K d)).val (x.next h) = Star.unitVec K (x.next h) := by
    funext i
    rw [fill_val,Matrix.of_apply,identityCell_val,Star.delta]
  simp only [leaf,bind_val,ref_val,Pulse.read,e]

def rollup [DecidableEq K] (d : Axis V) (x : Deck V K) :
    Pulse (Bin V K × (V → Twig V K)) := do
  let F ← gather d x
  let z ← build d x F
  putPackets d x F z

theorem rollup_time [DecidableEq K] (d : Axis V) (x : Deck V K) :
    (rollup d x).time ≤ 2048*(d.len+1)^2 := by
  have p := gather_time d x
  have a := build_time d x (gather d x).val
  have b := putPackets_time d x (gather d x).val (build d x (gather d x).val).val
  simp only [rollup,bind_time]
  have : 0 < (d.len+1)^2 := by positivity
  omega

end
end FastLDMI.Tier.Batch
