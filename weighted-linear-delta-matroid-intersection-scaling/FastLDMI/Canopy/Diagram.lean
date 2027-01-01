import FastLDMI.Canopy.Names

/-! # Building parents and the lower-side table -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable (d : Slot W k) (s : Fin k → Event V K) (q : V → ℤ)

def construct (ps : Fin k → Fin (k+1)) := do
  let p ← tab (slots k) fun a => do
    let e ← read s a
    let i ← ref e.hub
    let b ← read ps a
    resolve d q i b
  let b ← tab (slots k) fun a => do
    let e ← read s a
    let c ← ref e.scope
    tab (slots k) fun j => do
      let f ← read s j
      let i ← ref f.hub
      let l ← le j.val a.val
      let v ← bit c i
      Pulse.both l v
  let r ← tab (slots k) fun a => do
    let e ← read s a
    let i ← ref e.hub
    let y ← read q i
    Pulse.parity y
  let l ← tab (slots k) fun a => do
    let e ← read s a
    let v ← ref e.len
    Pulse.toNat v
  let _ ← ref d
  let _ ← ref p
  let _ ← ref b
  let _ ← ref r
  ref (Diagram.mk d p b r l)

theorem construct_val : (construct d s q (parent s)).val = plot d q s := by
  simp only [construct,bind_val,ref_val,tab_val,Pulse.read,resolve_val,parent,le,bit,
    parity_val,toNat_val,plot,location,tone]
  congr 1
  funext a b
  exact Bool.eq_iff_iff.mpr (by rw [both_val]; simp only [Fin.le_def,decide_eq_true_eq])

theorem construct_le (ps : Fin k → Fin (k+1)) :
    (construct d s q ps).time ≤ 30+k*132+k*k*21 := by
  have p := tab_le (slots k) (n:=44) (p:=fun a => do
    let e ← read s a
    let i ← ref e.hub
    let b ← read ps a
    resolve d q i b) (by
      intro a
      simp only [bind_time,Pulse.read,ref_time,ref_val]
      have := resolve_le d q (s a).hub (ps a)
      omega)
  have b := tab_le (slots k) (n:=10+k*21) (p:=fun a => do
    let e ← read s a
    let c ← ref e.scope
    tab (slots k) fun j => do
      let f ← read s j
      let i ← ref f.hub
      let l ← le j.val a.val
      let v ← bit c i
      Pulse.both l v) (by
      intro a
      simp only [bind_time,ref_time,ref_val,Pulse.read]
      refine (Nat.add_le_add_left (Nat.add_le_add_left (tab_le _ (n:=17) ?_) _) _).trans
        (by rw [slots_len]; omega)
      intro j
      simp only [bind_time,ref_time,le,bit,Pulse.both,test_time,ite_self]
      decide)
  have r := tab_le (slots k) (n:=25) (p:=fun a => do
    let e ← read s a
    let i ← ref e.hub
    let y ← read q i
    Pulse.parity y) (by intro; simp only [bind_time,Pulse.read,ref_time,parity_time]; decide)
  have l := tab_le (slots k) (n:=15) (p:=fun a => do
    let e ← read s a
    let v ← ref e.len
    Pulse.toNat v) (by
      intro a
      simp only [bind_time,Pulse.read,ref_time,ref_val]
      have := toNat_le (s a).len
      omega)
  rw [slots_len] at p b r l
  simp only [construct,bind_time,ref_time]
  nlinarith

end FastLDMI.Harvest.Code
