import FastLDMI.Global.Finder.Link
import FastLDMI.Pulse.Sum
import FastLDMI.Pulse.Scalar

/-! # Reading the resolved masks and the actual terminal gain -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]

namespace EmitWire
open Pulse
variable (tt : Axis T) (vv : Axis V) (u : Slots V) (i : V) 
    (ll : Axis (Axes T I)) (o : Slots (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K)
    (a b : Axes T (Axes T I))

variable (ii : Axis I) (t : Finset T) (w : Finset (Axes T I))

def gain := do
  let n ← countOn tt t fun _ => ref true
  let z ← Pulse.scalar .ofNat n
  let m ← Pulse.scalar .halve z
  toNat m

theorem gain_val : (gain tt t).val = t.card / 2 := by
  simp [gain,countOn_val,toNat_val,Pulse.scalar,Unary.apply]
  <;> omega

theorem gain_time : (gain tt t).time ≤ 30 + tt.len*21 := by
  have e := countOn_le tt t (f := fun _ => ref true) (n := 1) (fun _ => le_rfl)
  unfold gain
  simp only [bind_time,Pulse.scalar,ref_time,← Nat.add_assoc]
  refine (Nat.add_le_add (le_refl _) (toNat_le _)).trans ?_
  omega

def unpack := Pulse.mask ii fun i => do
  let z ← ref (inl i : I ⊕ I)
  let a ← ref (inr z : Axes T I)
  bit w a

theorem unpack_val : (unpack ii w).val = w.toRight.toLeft := by
  ext i
  simp [unpack,Pulse.mask_val,bit]

theorem unpack_time : (unpack ii w).time ≤ 4+ii.len*11 :=
  mask_le ii (n:=7) (fun _ => le_rfl)

def finish := do
  let z ← gain tt t
  let d ← unpack ii w
  let y ← join d z
  join t y

theorem finish_val : (finish tt ii t w).val = (t,w.toRight.toLeft,t.card / 2) := by
  simp only [finish,bind_val,gain_val,unpack_val,Pulse.join]

theorem finish_time : (finish tt ii t w).time ≤ 50+(tt.len+ii.len)*21 := by
  simp only [finish,bind_time,Pulse.join]
  have := gain_time tt t
  have := unpack_time ii w
  omega

end EmitWire

end
end FastLDMI.Global.Finder
