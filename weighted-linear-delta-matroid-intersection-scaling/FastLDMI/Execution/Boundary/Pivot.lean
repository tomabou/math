import FastLDMI.Execution.Boundary.Page

/-! # Each bit of the restoration mask and the induced pivot call -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]
open Script
variable (p)

def pivotBit (active : Finset T) (s : Finset I) (j : V) : Script p Bool :=
  Script.view j
    (fun t => do
      let z ← bit active t
      choose z (fun _ => truth false) (fun _ => truth true))
    (fun k => Script.view k (bit s) (bit s))

def restore (a : Mat V K) (x : Archive m i K) : Script p (Mat V K) := do
  let l ← slot x.active
  let s ← slot x.snap
  let v ← slot s.saved
  let o ← slot v.saved
  let q ← mask p.cfg.both (pivotBit p l o)
  let t ← invoke (.pivot a q)
  Script.right t

theorem pivotBit_eq (x : Archive m i K) (j : V) :
    Same (pivotBit p x.active x.snap.saved.saved j) (maskBit x j) := by
  unfold pivotBit maskBit
  apply Same.view
  · intro
    refine Same.seq (Same.bit _ _) fun _ => ?_
    apply Same.branch <;> exact ⟨rfl,rfl⟩
  · intro
    apply Same.view <;> exact fun _ => Same.bit _ _

theorem restore_eq (a : Mat V K) (x : Archive m i K) :
    Same (restore p a x) (Global.restore p.cfg a x) := by
  unfold restore Global.restore pivotMask
  iterate 4
    refine Same.seq (Same.slot _) fun _ => ?_
  rename_i l s v o
  apply Same.seq
  · apply Same.mask
    intro j
    exact pivotBit_eq p ⟨l,x.price,x.marks,⟨⟨o,v.visible,v.offset⟩,s.bank,s.tree⟩⟩ j
  intro
  refine Same.seq (Same.invoke (.pivot _ _)) fun _ => ?_
  exact Same.right _

end
end FastLDMI.Boundary
