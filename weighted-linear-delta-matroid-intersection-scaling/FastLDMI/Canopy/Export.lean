import FastLDMI.Canopy.Price
import FastLDMI.Canopy.Contacts
import FastLDMI.Canopy.Certificate

/-! # A complete metered chart-release program for an indexed instruction tape -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable [DecidableEq K] (v : Axis (Axes T I)) (r : Axis I) (z : Axis W)
    (u : Axis (Axes W I)) (d : Slot W k) (s : Fin k → Event (Axes T I) K)
    (Y : Stripe (Axes T I) K) (q : Axes T I → ℤ) (B : Matrix (Axes T I) (Axes T I) K)

def expand := do
  let j ← Number.compute v s
  let l ← fst j
  let p ← snd j
  let g ← construct d s q p
  let o ← build z g
  let b ← sites r d q l
  let a ← allPtrs v (r.sum r) d s
  let m ← allGroups v s Y
  let C ← contacts v u d s m a Y B
  let F ← factors z u d s a
  let y ← ref Y.q
  let prices ← tab u (value d s y)
  let _ ← ref o
  let _ ← ref b
  let _ ← ref C
  let _ ← ref F
  ref (Canopy.mk o b C F prices)

theorem expand_val [Fintype T] [Fintype I] {S : Chart T I K} {U : Finset (Axes T I)}
    (w : Unroll.Path (plant S) U s) :
    (expand v r z u d s (w.x 0) (paint w) B).val = finished d w B := by
  simp only [expand,bind_val,Number.compute_val,Pulse.fst,Pulse.snd,construct_val,build_val,
    sites_val,allGroups_val,show (allPtrs v (r.sum r) d s).val = pointers d s from allPtrs_val ..,
    contacts_val,factors_val,tab_val,ref_val,value_val]
  rfl

theorem sum_len {X Y : Type} (x : Axis X) (y : Axis Y) :
    (x.sum y).len = x.len+y.len := by simp [Axis.len,Axis.indices]

set_option maxHeartbeats 800000 in
theorem expand_le (vk : k ≤ v.len) (kh : k < 2^h) (v0 : v.len ≤ n) (r0 : r.len ≤ n)
    (z0 : z.len ≤ n) (u0 : u.len ≤ n) :
    (expand v r z u d s Y q B).time ≤ 2000*(n+1)^2*(h+1) := by
  unfold expand
  refine (block (Number.compute_time v s vk) (fun j =>
    block (n:=2) (p:=fst j) le_rfl (fun l =>
    block (n:=2) (p:=snd j) le_rfl (fun p =>
    block (construct_le d s q p) (fun g =>
    block (build_le z g) (fun _ =>
    block (sites_le r d q l) (fun _ =>
    block (allPtrs_le v (r.sum r) d s) (fun a =>
    block (allGroups_le v s Y) (fun m =>
    block (contacts_le v u d s m a Y B kh) (fun _ =>
    block (factors_le z u d s a) (fun _ =>
    local_block (fun y =>
    block (m:=9) (tab_le u (value_le d s y)) (fun _ => le_rfl))))))))))))).trans ?_
  have kn := vk.trans v0
  rw [sum_len]
  calc
    _ ≤ 80*(n+1)^2+1+(2+1+(2+1+(30+n*132+n*n*21+1+(250*(n+1)^2+1+
        (4+n*46+1+(19+(n+n)*5+n*(44+(n+n)*15)+1+(16+n*(40+n*13)+1+
        (4+n*(4+n*(162+h*67+4)+4)+1+(4+n*(4+n*69+4)+1+(2+(4+n*35+1+9))))))))))) :=
      by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (n*n*h),Nat.zero_le (n*h)]

end FastLDMI.Harvest.Code
