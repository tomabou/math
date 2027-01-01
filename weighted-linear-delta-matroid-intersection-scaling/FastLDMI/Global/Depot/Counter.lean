import FastLDMI.Global.Depot.Level

/-! # Scalar construction of the address list -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Depot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


def push {A : Type} (x : A) (l : List A) : ℕ → Pulse (List A)
  | 0 => do
    let _ ← ref false
    ref l
  | n+1 => do
    let _ ← ref true
    let _ ← minus (n+1) 1
    let r ← push x l n
    cons x r

theorem push_val {A : Type} (x : A) (l : List A) (n : ℕ) :
    (push x l n).val = List.replicate n x ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp [push,Pulse.cons,ih,List.replicate_succ]

theorem push_time {A : Type} (x : A) (l : List A) (n : ℕ) :
    (push x l n).time = 3+n*14 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [push,bind_time,ref_time,minus,Pulse.cons,ih,Nat.succ_mul];omega

def per (i : V) (γ : ℕ) (l : List (V × ℕ)) : ℕ → Pulse (List (V × ℕ))
  | 0 => do
    let _ ← ref false
    ref l
  | h+1 => do
    let _ ← ref true
    let _ ← minus (h+1) 1
    let r ← per i γ l h
    let c ← plus γ γ
    let p ← Pulse.join i (h+1)
    push p r c

theorem per_val (i : V) (γ : ℕ) (l : List (V × ℕ)) (H : ℕ) :
    (per i γ l H).val = lanes i γ H ++ l := by
  induction H with
  | zero => rfl
  | succ h ih =>
    simp only [per,bind_val,ih,lanes,push_val,copies,plus,Pulse.join,List.append_assoc,two_mul]

theorem per_time (i : V) (γ : ℕ) (l : List (V × ℕ)) (H : ℕ) :
    (per i γ l H).time = 3+H*(21+28*γ) := by
  induction H with
  | zero => rw [zero_mul];rfl
  | succ h ih =>
    simp only [per,bind_time,bind_val,ref_time,ih,push_time,minus,plus,Pulse.join,Nat.succ_mul]
    omega

def enumerate (v : Axis V) (γ : ℕ) := do
  let n ← ref v.len
  let h ← log n
  roll v.indices ref [] fun i r => per i γ r h

theorem enumerate_val (v : Axis V) (γ : ℕ) : (enumerate v γ).val = entries v γ := by
  simp only [enumerate,bind_val,ref_val,log_val,roll_val,per_val,entries,register]
  generalize v.len.log2+1 = H
  generalize v.indices = l
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem enumerate_time (v : Axis V) (γ : ℕ) :
    (enumerate v γ).time ≤ 20+v.len*(34+(v.len.log2+1)*(21+28*γ)) := by
  unfold enumerate
  simp only [bind_time,ref_time,ref_val,log_val]
  have h := roll_le (n:=1) v.indices (p:=ref) [] (fun i r => per i γ r (v.len.log2+1))
    (fun _ => le_rfl) (fun i r => (per_time i γ r (v.len.log2+1)).le)
  have := log_le v.len
  unfold Axis.len at *
  linarith

end
end FastLDMI.Global.Depot
