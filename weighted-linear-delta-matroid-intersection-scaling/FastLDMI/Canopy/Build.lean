import FastLDMI.Canopy.Color
import FastLDMI.Pulse.Block

/-! # Complete tree array construction -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable (z : Axis W) (g : Diagram W k)

def build := do
  let a ← edgeSet z g
  let r ← vertices z g a
  let p ← tab z (source g)
  let q ← tab z (target g a)
  let o ← position z p q
  let l ← tab z (length z g)
  let b ← sides z g
  let c ← tab z (shade z a b)
  let _ ← ref a
  let _ ← ref r
  let _ ← ref p
  let _ ← ref q
  let _ ← ref o
  let _ ← ref l
  let _ ← ref b
  ref (Tree.mk r a p q c b o l)

theorem build_val : (build z g).val = g.tree := by
  simp only [build,bind_val,ref_val,edgeSet_val,vertices_val,tab_val,source_val,target_val,
    length_val,sides_val,shade_val,position_val]
  rfl

theorem build_le : (build z g).time ≤ 250*(z.len+1)^2 := by
  unfold build
  refine (block (edgeSet_le z g) (fun a =>
    block (vertices_le z g a) (fun _ =>
    block (tab_le z (source_le g)) (fun p =>
    block (tab_le z (target_le g a)) (fun q =>
    block (position_le z p q) (fun _ =>
    block (tab_le z (length_le z g)) (fun _ =>
    block (sides_le z g) (fun b =>
    block (m:=15) (tab_le z (shade_le z a b)) (fun _ => le_rfl))))))))).trans ?_
  nlinarith

end FastLDMI.Harvest.Code
