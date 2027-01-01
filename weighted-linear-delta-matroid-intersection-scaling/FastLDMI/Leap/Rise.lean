import FastLDMI.Leap.Fan

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap.Code
open Arbor Polar Motion Isle Stability Rise Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def writePrice (v : Axis V) (C : Finset V) (x : Store V K) (h : V) (u : ℤ) := do
  let b ← read x.m h
  tab v fun i => do
    let a ← bit C i
    let q ← read x.q i
    test a (fun _ => do
      let e ← equal v i b
      test e (fun _ => intAdd q u) (fun _ => intSub q u)) (fun _ => ref q)

theorem writePrice_val (v : Axis V) (C : Finset V) (x : Store V K) (h : V) (u : ℤ) :
    (writePrice v C x h u).val = upward C x h u := by
  simp only [writePrice,bind_val,Pulse.read,tab_val,test_val,bit,equal,decide_eq_true_eq,
    intAdd,intSub,ref_val,upward]
  rfl

theorem writePrice_le (v : Axis V) (C : Finset V) (x : Store V K) (h : V) (u : ℤ) :
    (writePrice v C x h u).time ≤ 8+v.len*23 := by
  refine (block (le_refl 3) fun _ => tab_le v (n:=19) ?_).trans (by omega)
  intro i
  simp only [bind_time,test_time,bit,Pulse.read,equal,intAdd,intSub,ref_time]
  split_ifs <;> decide

def writeNodes (v : Axis V) (x : Store V K) (d : Decision V K) (h : V) (u : ℤ) := do
  let b ← read x.m h
  let r ← Grove.Code.normals v x d
  tab v fun i => do
    let e ← equal v i b
    let t ← read x.nodes i
    test e (fun _ => Grove.Code.growNode x.B r u t) (fun _ => ref t)

theorem writeNodes_val (v : Axis V) (x : Store V K) (d : Decision V K) (h : V) (u : ℤ) :
    (writeNodes v x d h u).val = lengthen x d h u := by
  simp only [writeNodes,bind_val,Pulse.read,tab_val,test_val,equal,decide_eq_true_eq,
    Grove.Code.normals_val,Grove.Code.growNode_val,ref_val]
  rfl

theorem writeNodes_le (v : Axis V) (x : Store V K) (d : Decision V K) (h : V) (u : ℤ) :
    (writeNodes v x d h u).time ≤ 14+v.len*343 := by
  refine (block (le_refl 3) fun _ => block (Grove.Code.normals_le ..) fun r =>
    tab_le v (n:=39) ?_).trans (by omega)
  intro i
  simp only [bind_time,test_time,equal,Pulse.read,ref_time]
  split
  · have := Grove.Code.growNode_le x.B r u (x.nodes i)
    omega
  decide

def middle (v : Axis V) (C : Finset V) (x : Store V K) (d : Decision V K) (h : V) (u : ℤ) := do
  let q ← writePrice v C x h u
  let a ← writeNodes v x d h u
  Grove.Code.assemble x.m q x.B a

theorem middle_val (v : Axis V) (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ) :
    (middle v C x (sweep x h f) h u).val = raised C x h f u := by
  simp only [middle,bind_val,writePrice_val,writeNodes_val,Grove.Code.assemble_val]; rfl

theorem middle_le (v : Axis V) (C : Finset V) (x : Store V K) (d : Decision V K) (h : V) (u : ℤ) :
    (middle v C x d h u).time ≤ 40+v.len*366 := by
  exact (block (writePrice_le ..) fun _ => block (writeNodes_le ..) fun _ =>
    (Grove.Code.assemble_time ..).le).trans (by omega)


end
end FastLDMI.Leap.Code
