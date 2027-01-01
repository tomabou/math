import FastLDMI.Shear.Pending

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

def hit (w : Axis W) (g : W → K) (f : V → K) (j : V) (A : Matrix V W K) := do
  let z ← read f j
  let t ← fzero z
  test t (fun _ => ref A) fun _ => do
    let u ← read A j
    let a ← tab w fun i => do
      let b ← read u i
      let c ← read g i
      let d ← fmul c z
      fadd b d
    let p ← Pulse.put A j a
    ref (Matrix.of p)

theorem hit_val (w : Axis W) (g : W → K) (f : V → K) (j : V) (A : Matrix V W K)
    (i : V) (k : W) :
    (hit w g f j A).val i k = if i = j then A j k + g k * f j else A i k := by
  simp only [hit,bind_val,Pulse.read,fzero,test_val,decide_eq_true_eq]
  by_cases a : f j = 0
  · split_ifs <;> simp_all
  simp only [if_neg a,ref_val,Matrix.of_apply,Pulse.put,tab_val,bind_val,Pulse.read,fadd,fmul]
  by_cases v : i = j <;> simp [v]

theorem hit_time (w : Axis W) (g : W → K) (f : V → K) (j : V) (A : Matrix V W K) :
    (hit w g f j A).time ≤ 50 + if f j ≠ 0 then 20*w.len else 0 := by
  have v := tab_le w (p:=fun i => do
    let b ← read (A j) i
    let c ← read g i
    let d ← fmul c (f j)
    fadd b d) (n:=15) (fun _ => le_rfl)
  simp only [hit,bind_time,Pulse.read,fzero,test_time,decide_eq_true_eq,ref_time,Pulse.put]
  simp only [Pulse.read] at v
  by_cases d : f j = 0
  · rw [if_pos d];omega
  rw [if_neg d,if_pos d]
  omega

def sparse (w : Axis W) (l : List V) (h : V) (f : V → K) (A : Matrix V W K) := do
  let g ← read A h
  roll l ref A (hit w g f)


end
end FastLDMI.Shear
