import FastLDMI.TS2.Flat.Read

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

def mark (i : V) (v : V → Bool) := Pulse.put v i true

def mask (d : Axis V) (x : List V) := do
  let v ← tab d fun _ => ref false
  let z ← roll x ref v mark
  Pulse.mask d (read z)

theorem mark_val (x : List V) (i : V) :
    (roll x ref (fun _ => false) mark).val i = true ↔ i ∈ x := by
  induction x with
  | nil => simp [roll]
  | cons y x ih =>
    change Function.update (roll x ref (fun _ => false) mark).val y true i = true ↔ _
    simp only [Function.update_apply,List.mem_cons]
    split <;> simp_all

theorem mask_val (d : Axis V) (x : List V) : (mask d x).val = x.toFinset := by
  ext i
  simp only [mask,bind_val,Pulse.mask_val,Axis.mem_bits,tab_val,ref_val,Pulse.read,
    List.mem_toFinset]
  exact mark_val x i

theorem mask_time (d : Axis V) (x : List V) :
    (mask d x).time ≤ 13+d.len*12+x.length*11 := by
  have a := tab_le d (p:=fun _ => ref false) (n:=1) (fun _ => le_rfl)
  have b := roll_le x (fun _ => false) mark (p:=ref) (n:=1) (m:=4)
    (fun _ => le_rfl) (fun _ _ => le_rfl)
  have c := Pulse.mask_le d (p:=read (roll x ref (fun _ => false) mark).val)
    (n:=3) (fun _ => le_rfl)
  simp only [mask,bind_time,tab_val,ref_val]
  norm_num at a b c
  omega

def readSet (d : Axis V) (R : List (List V)) (i : ℕ) := do
  let x ← get i R
  mask d x

theorem read_val (d : Axis V) (R : List (List V)) (i : ℕ) :
    (readSet d R i).val = (get i R).val.toFinset := by
  rw [readSet,bind_val,mask_val]

theorem read_time (z : Cards h B f R) (d : Axis V) (i : ℕ) (a : i < Fintype.card V) :
    (readSet d R i).time ≤ 14 + 31*Fintype.card V := by
  have c := mask_time d (get i R).val
  rw [Axis.length_eq] at c
  have x := z.len i
  have y := get_time i R
  rw [readSet,bind_time]
  omega

end Flat

end
end FastLDMI.TS2
