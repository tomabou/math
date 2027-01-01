import FastLDMI.Canopy.Track
import FastLDMI.Pulse.Scalar
import FastLDMI.Unroll.Locate

/-! # Paid address maps, including the two distinguished names -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]

def indices (z : k+2 ≤ m) := do
  let l ← verified (P:=fun t => t = k+1) (plus k 1) rfl fun e h =>
    ref (⟨e,by omega⟩ : Fin m)
  let r ← ref (⟨k,by omega⟩ : Fin m)
  let u ← tab (slots k) fun i => ref (⟨i.val,by omega⟩ : Fin m)
  let t ← tab (slots m) fun j => Pulse.restrict k j.val
  let p ← Pulse.join u t
  let q ← Pulse.join l r
  Pulse.join q p

def numbering (z : k+2 ≤ m) := do
  let d := Slot.ofBound z
  verified (P:=fun t => t = ((d.even,d.odd),d.key,d.decode)) (indices z)
    (by simp only [indices,verified_val,plus,bind_val,Pulse.join,ref_val,tab_val,restrict_val]; rfl)
    fun t eq => do
      verified (P:=fun x => x = (d.even,d.odd)) (fst t)
        (congrArg Prod.fst eq) fun x hx =>
      verified (P:=fun y => y = (d.key,d.decode)) (snd t)
        (congrArg Prod.snd eq) fun y hy =>
      ref (⟨x.1,x.2,y.1,y.2,by rw [hx,hy]; exact d.first,by rw [hx,hy]; exact d.last,
        by rw [hx]; exact d.apart,by rw [hy]; exact d.lookup⟩ : Slot (Fin m) k)

theorem numbering_val (z : k+2 ≤ m) : (numbering z).val = Slot.ofBound z := by
  simp only [numbering,verified_val,indices,plus,bind_val,Pulse.join,ref_val,tab_val,restrict_val]
  rfl

theorem numbering_le (z : k+2 ≤ m) : (numbering z).time ≤ 56+k*5+m*11 := by
  have a := tab_le (slots k) (p:=fun i => ref (⟨i.val,by omega⟩ : Fin m))
    (n:=1) (fun _ => le_rfl)
  have b := tab_le (slots m) (p:=fun i => Pulse.restrict k i.val)
    (n:=7) (fun i => (restrict_time ..).le)
  rw [slots_len] at a b
  simp only [numbering,indices,bind_time,ref_time,plus,Pulse.join,verified_time,fst,snd]
  omega

def resolve (d : Slot W k) (q : V → ℤ) (i : V) (a : Fin (k+1)) := do
  let r ← Pulse.restrict k a.val
  Pulse.cases r (fun _ => do
    let x ← read q i
    let b ← Pulse.parity x
    test b (fun _ => ref d.odd) (fun _ => ref d.even))
    (fun j => do
      let u ← ref d.key
      read u j)

theorem resolve_val (d : Slot W k) (q : V → ℤ) (i : V) (a : Fin (k+1)) :
    (resolve d q i a).val = d.resolve (tone q i) a := by
  simp only [resolve,bind_val,restrict_val,cases_val,Pulse.read,ref_val,parity_val,test_val,
    Slot.resolve,Slot.center,tone]
  by_cases h : a.val < k <;> simp only [h,↓reduceDIte]

theorem resolve_le (d : Slot W k) (q : V → ℤ) (i : V) (a : Fin (k+1)) :
    (resolve d q i a).time ≤ 34 := by
  simp only [resolve,bind_time,restrict_time,cases_time,Pulse.read,ref_time,parity_time,test_time,ite_self]
  split <;> decide

end FastLDMI.Harvest.Code
