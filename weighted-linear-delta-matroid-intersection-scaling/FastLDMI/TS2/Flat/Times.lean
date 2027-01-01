import FastLDMI.TS2.Flat.Api

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

variable {J : Api V K}

def times {D : Type} (g : ℕ → Pulse D) : ℕ → ℕ → Pulse (List D)
  | 0, _ => do
    let _ ← ref true
    ref []
  | m+1, i => do
    let _ ← ref false
    let _ ← ref m
    let z ← g i
    let j ← Pulse.plus i 1
    let w ← times g m j
    Pulse.cons z w

theorem times_val {D : Type} (g : ℕ → Pulse D) (n i : ℕ) :
    (times g n i).val = List.ofFn (fun j : Fin n => (g (i+j.val)).val) := by
  induction n generalizing i with
  | zero => simp [times]
  | succ n ih =>
    rw [times,List.ofFn_succ]
    simp only [bind_val,Pulse.plus,Pulse.cons,ih,Fin.val_zero,Fin.val_succ,Nat.add_zero]
    congr 2
    funext j
    rw [show i+1+j.val = i+(j.val+1) by omega]

theorem times_time {D : Type} (g : ℕ → Pulse D) (n i : ℕ)
    (a : ∀ j : Fin n, (g (i+j.val)).time ≤ k) :
    (times g n i).time ≤ 3+n*(k+18) := by
  induction n generalizing i with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact Nat.le_refl 3
  | succ n ih =>
    have b := a 0
    rw [Fin.val_zero,Nat.add_zero] at b
    have c := ih (i+1) fun j => by
      convert a j.succ using 3
      simp only [Fin.val_succ];omega
    rw [times,Nat.succ_mul]
    simp only [bind_time,Pulse.plus,ref_time,Pulse.cons]
    omega

def append {D : Type} (x y : List D) := roll x ref y Pulse.cons

theorem append_val {D : Type} (x y : List D) : (append x y).val = x ++ y := by
  induction x with
  | nil => rfl
  | cons i x ih => exact congrArg (i :: ·) ih

theorem append_time {D : Type} (x y : List D) : (append x y).time ≤ 3 + x.length*12 :=
  roll_le x y Pulse.cons (p:=ref) (n:=1) (m:=5) (fun _ => le_rfl) (fun _ _ => le_rfl)

end Flat

end
end FastLDMI.TS2
