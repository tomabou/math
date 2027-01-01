import FastLDMI.Shear.Follow

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

def replace (v : Axis V) (M : Matrix V V K) (h : V) (d : V → K) := do
  let r ← read M h
  let t ← tab v fun j => do
    let g ← read r j
    let b ← read d j
    fadd g b
  let s ← Pulse.put M h t
  ref (Matrix.of s)

theorem replace_val (v : Axis V) (M : Matrix V V K) (h : V) (f : V → K) :
    (replace v M h (change f M)).val = add h f * M := by
  ext i j
  rw [left]
  simp only [replace,bind_val,ref_val,Pulse.put,tab_val,Pulse.read,fadd,of_apply]
  by_cases k : i = h <;> simp [k,change]

theorem replace_le (v : Axis V) (M : Matrix V V K) (h : V) (d : V → K) :
    (replace v M h d).time ≤ 20*(v.len+1) := by
  simp only [replace,bind_time,Pulse.read,Pulse.put,ref_time]
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (tab_le _ (n:=11) (fun _ => le_rfl)) _) _) _)
  omega

def deliver (v : Axis V) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (carry : Bool) (A : Matrix V W K) (p : Packet V W K) := do
  let B ← fst p
  let t ← snd p
  let r ← fst t
  let M ← snd t
  let d ← follow v C l f M
  let N ← replace v M h d
  let q ← test carry (fun _ => do
    let g ← read A h
    let y ← Pulse.join g d
    Pulse.cons y r) (fun _ => ref r)
  let z ← Pulse.join q N
  Pulse.join B z

theorem deliver_val (v : Axis V) (u : Legal C o) (b carry : Bool) (A : Matrix V W K)
    (d : p.2.2 = L * cut C 1) :
    (deliver v C (listing v C) o.hub (dir b o) carry A p).val =
    (p.1,(if carry then (A o.hub, change (dir b o) p.2.2)::p.2.1 else p.2.1),
      map b o * p.2.2) := by
  simp only [deliver,bind_val,fst,snd,follow_val v u b d,replace_val,test_val,Pulse.read,
    Pulse.join,Pulse.cons,ref_val,map]

theorem deliver_le (v : Axis V) (C : Finset V) (h : V) (f : V → K) (carry : Bool)
    (A : Matrix V W K) (p : Packet V W K) :
    (deliver v C (listing v C) h f carry A p).time ≤ 300*extent v C := by
  have d := follow_le v C f p.2.2
  have w := replace_le v p.2.2 h (follow v C (listing v C) f p.2.2).val
  simp only [deliver,bind_time,bind_val,fst,snd,test_time,Pulse.read,Pulse.join,Pulse.cons,ref_time]
  unfold extent at *
  split <;> omega


end
end FastLDMI.Shear
