import FastLDMI.Peel.Read

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable [DecidableEq K]

def useTag (l h m z : ℕ) : Pulse Bool := do
  let y ← Pulse.lt 0 z
  let a ← Pulse.le l m
  let b ← Pulse.le m h
  test y (fun _ => test a (fun _ => ref b) (fun _ => ref false)) (fun _ => ref false)

theorem useTag_val (l h m z : ℕ) : (useTag l h m z).val = decide (0 < z ∧ l ≤ m ∧ m ≤ h) := by
  simp only [useTag,Pulse.le,Pulse.lt,bind_val,ref_val,test_val,decide_eq_true_eq]
  split_ifs <;> simp_all

theorem useTag_le (l h m z : ℕ) : (useTag l h m z).time ≤ 17 := by
  simp only [useTag,Pulse.le,Pulse.lt,bind_time,ref_time,test_time]
  split_ifs <;> decide

def enroll (v : Axis V) (D : Finset V) (l h : ℕ) (o : Event V K) (xs : List (Item V K)) := do
  let C ← ref o.scope
  let m ← countOn v C (fun _ => ref true)
  let z ← countOn v D (bit C)
  let q ← useTag l h m z
  test q (fun _ => do
    let p ← Pulse.join m o
    Pulse.cons p xs) (fun _ => ref xs)

theorem enroll_val (v : Axis V) (D : Finset V) (l h : ℕ) (o : Event V K) (xs : List (Item V K)) :
    (enroll v D l h o xs).val = if flag D l h o then tag o :: xs else xs := by
  have p : (D.filter fun i => (bit o.scope i).val) = D ∩ o.scope := by
    ext; simp [bit]
  simp only [enroll,bind_val,ref_val,countOn_val,p,useTag_val,test_val,Pulse.join,Pulse.cons,decide_eq_true_eq,flag,marked,
    tag,card_pos]
  simp

theorem enroll_le (v : Axis V) (D : Finset V) (l h : ℕ) (o : Event V K) (xs : List (Item V K)) :
    (enroll v D l h o xs).time ≤ 45 + 44*v.len := by
  have x := countOn_le v o.scope (f:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have y := countOn_le v D (f:=bit o.scope) (n:=3) (fun _ => le_rfl)
  have z := useTag_le l h (countOn v o.scope (fun _ => ref true)).val
    (countOn v D (bit o.scope)).val
  simp only [enroll,ref_val,ref_time,bind_time,test_time,Pulse.join,Pulse.cons]
  split <;> omega

def index (v : Axis V) (D : Finset V) (l h : ℕ) (r : List (Event V K)) :=
  roll r ref [] (enroll v D l h)

theorem index_val (v : Axis V) (D : Finset V) (l h : ℕ) (r : List (Event V K)) :
    (index v D l h r).val = (r.filter (flag D l h)).map tag := by
  induction r with
  | nil => rfl
  | cons o r ih =>
    change (enroll v D l h o (index v D l h r).val).val = _
    rw [enroll_val,ih,List.filter_cons]
    split <;> rfl

theorem index_le (v : Axis V) (D : Finset V) (l h : ℕ) (r : List (Event V K)) :
    (index v D l h r).time ≤ 3 + r.length*(52+44*v.len) :=
  (roll_le r [] _ (p:=ref) (n:=1) (fun _ => le_rfl) (enroll_le v D l h)).trans
    (by apply Nat.add_le_add_left;apply Nat.mul_le_mul_left;omega)

end
end FastLDMI.Peel
