import FastLDMI.Grove.Sparse

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def common (v : Axis V) (m : V → V) (i j : V) := do
  let a ← read m i
  let b ← read m j
  equal v a b

theorem common_val (v : Axis V) (m : V → V) (i j : V) :
    (common v m i j).val ↔ m i = m j := decide_eq_true_iff

theorem common_time (v : Axis V) (m : V → V) (i j : V) :
    (common v m i j).time = 11 := rfl

def exterior (v : Axis V) (B : Matrix V V K) (d : Decision V K) (i j : V) := do
  let c ← common v d.group i j
  let t ← read d.mode i
  let y ← Hunt.Code.sameKind K t .full
  let g ← Pulse.both c y
  test g (fun _ => ref 0) (fun _ => transfer v d (cell B) i j)

theorem exterior_val (v : Axis V) (B : Matrix V V K) (d : Decision V K) (i j : V) :
    (exterior v B d i j).val = d.outer B i j := by
  simp only [exterior,bind_val,test_val,both_val,common_val,Pulse.read,Hunt.Code.sameKind_val,
    ref_val,transfer_val v d (cell_val B),Motion.Code.sparse_outer]

theorem exterior_le (v : Axis V) (B : Matrix V V K) (d : Decision V K) (i j : V) :
    (exterior v B d i j).time ≤ 120 := by
  exact (block (common_time ..).le fun _ => block (le_refl 3) fun _ =>
    block (Hunt.Code.sameKind_le ..) fun _ => block (both_time ..).le fun _ =>
    Grove.Code.branch _ (n:=64+4*7) (by rw [ref_time]; decide)
      (transfer_le v d (fun i j => (cell_time B i j).le) i j)).trans (by decide)

def restored (v : Axis V) (i j : V) (z : Option (Store V K × (V → K))) :=
  Pulse.cases z (fun _ => ref 0) (fun a => do
    let b ← Pulse.fst a
    let e ← common v b.m i j
    test e (fun _ => ref 0) (fun _ => cell b.B i j))

theorem restored_val (v : Axis V) (i j : V) (z : Option (Store V K × (V → K))) :
    (restored v i j z).val = match z with
    | none => 0
    | some (b,_) => decoded b.toBed i j := by
  cases z with
  | none => rfl
  | some t =>
    simp only [restored,Pulse.cases,bind_val,test_val,ref_val,Pulse.fst,cell_val,common_val,decoded]

theorem restored_le (v : Axis V) (i j : V) (z : Option (Store V K × (V → K))) :
    (restored v i j z).time ≤ 27 := by
  cases z with
  | none => exact (show 4 ≤ 27 by decide)
  | some t =>
    simp only [restored,Pulse.cases,bind_time,test_time,ref_time,cell_time,common_time,Pulse.fst]
    split <;> decide

def opened (v : Axis V) (x : Store V K) (i j : V) := do
  let k ← Pulse.join x i
  let w ← Pulse.eval (Arbor.Code.find v K) k
  restored v i j w

theorem opened_val (v : Axis V) (x : Store V K) (i j : V) :
    (opened v x i j).val = match below x i with
    | none => 0
    | some (y,_) => decoded y.toBed i j := by
  simp only [opened,bind_val,Pulse.join,Pulse.eval,restored_val]

theorem opened_le (v : Axis V) (x : Store V K) (i j : V) :
    (opened v x i j).time ≤ 354 := by
  exact block (le_refl 4) fun _ => block (eval_le ..) fun _ => restored_le ..


end
end FastLDMI.Grove.Code
