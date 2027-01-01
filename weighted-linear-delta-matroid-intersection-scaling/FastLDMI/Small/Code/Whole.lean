import FastLDMI.Small.Code.Twice

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


def fillCell (v : Axis V) (m : V → V) (S : V → Answer V K) (A : Matrix V V K) (i j : V) := do
  let s ← read m i
  let t ← read m j
  let b ← equal v s t
  test b (fun _ => do
    let x ← read S s
    let B ← ref x.out.B
    cell B i j) (fun _ => cell A j i)

def contact (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K)
    (w : V → List V) := do
  let A ← twice v C x S w
  slab v v C C (fillCell v x.m S A)

theorem contact_val (v : Axis V) (z : Surface P (inside C) x.toBed M)
    (S : V → Answer V K) :
    (contact v C x S (bank v C x.m)).val = cut C (joined C x S).B := by
  rw [contact,bind_val]
  apply square_val
  intro i a j b
  simp only [fillCell,bind_val,Pulse.read,ref_val,equal,test_val,decide_eq_true_eq,cell_val,
    joined,Matrix.of_apply]
  split
  · rfl
  exact twice_val v z S i a j b (by assumption)

theorem contact_le (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K) :
    (contact v C x S (bank v C x.m)).time ≤ 750*extent v C+60*crosses C x.m := by
  apply le_trans (block (twice_le v C x S) (fun A =>
    square_time v C (n:=35) (o:=fillCell v x.m S A) (by
      intro i _ j _
      simp only [fillCell,bind_time,test_time,ref_time,equal,Pulse.read,cell_time]
      split <;> decide)))
  unfold extent; omega

def rootMap (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K) :=
  tab v fun i => do
    let b ← bit C i
    test b (fun _ => do
      let j ← read m i
      let x ← read S j
      let a ← ref x.out.m
      read a i) (fun _ => ref i)

def prices (v : Axis V) (m : V → V) (S : V → Answer V K) :=
  tab v fun i => do
    let j ← read m i
    let x ← read S j
    let a ← ref x.out.q
    read a i

def records (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K) :=
  tab v fun i => do
    let b ← bit C i
    test b (fun _ => do
      let j ← read m i
      let x ← read S j
      let a ← ref x.out.nodes
      read a i) (fun _ => ref Twig.point)

def entrance (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K)
    (w : V → List V) := do
  let m ← rootMap v C x.m S
  let q ← prices v x.m S
  let B ← contact v C x S w
  let a ← records v C x.m S
  Grove.Code.assemble m q B a

theorem entrance_val (v : Axis V) (z : Surface P (inside C) x.toBed M)
    (S : V → Answer V K) : (entrance v C x S (bank v C x.m)).val = start C x S := by
  simp only [entrance,bind_val,contact_val v z,rootMap,prices,records,tab_val,
    Grove.Code.assemble_val,test_val,ref_val,Pulse.read,bit,decide_eq_true_eq]
  rfl

theorem entrance_le (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K) :
    (entrance v C x S (bank v C x.m)).time ≤ 900*extent v C+60*crosses C x.m := by
  have a : (rootMap v C x.m S).time ≤ 4+v.len*(20+4) := by
    apply tab_le (n:=20); intro i
    simp only [bind_time,test_time,Pulse.read,ref_time,bit]; split <;> decide
  have b : (prices v x.m S).time ≤ 4+v.len*(20+4) := by
    apply tab_le (n:=20); intro i; simp only [bind_time,Pulse.read,ref_time]; decide
  have d : (records v C x.m S).time ≤ 4+v.len*(20+4) := by
    apply tab_le (n:=20); intro i
    simp only [bind_time,test_time,Pulse.read,ref_time,bit]; split <;> decide
  have := contact_le v C x S
  simp only [entrance,bind_time,Grove.Code.assemble_time]
  unfold extent at *; omega


end
end FastLDMI.Small.Code
