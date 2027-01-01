import FastLDMI.Grove.Twig

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

theorem branch {A : Type} (c : Bool) {l r : Unit → Pulse A} {n : ℕ}
    (a : (l ()).time ≤ n) (b : (r ()).time ≤ n) : (test c l r).time ≤ 2+n := by
  rw [test_time]
  apply Nat.add_le_add_left
  split <;> assumption

def leafCell (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K)
    (i j : V) := do
  let c ← bit C i
  let a ← bit C j
  let b ← Pulse.both c a
  test b (fun _ => do
    let h ← read x.m i
    let t ← read x.nodes h
    inspectTwig t (fun _ => ref 0) (fun R _ => do
      let s ← equal v h i
      let r ← cell R i j
      test s (fun _ => do
        let k ← read m i
        let y ← read d.row k
        let z ← cell R k j
        let u ← fmul y z
        fadd r u) (fun _ => ref r))
      (fun _ _ _ _ => ref 0)) (fun _ => ref 0)

theorem leafCell_val (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (i j : V) :
    (leafCell v C m x d i j).val = leafBasis C m x d i j := by
  simp only [leafCell,bind_val,test_val,both_val,bit,decide_eq_true_eq,Pulse.read,twig_val,
    ref_val,equal,cell_val,fadd,fmul,leafBasis,cut,of_apply,revise,pad]
  by_cases t : i ∈ C ∧ j ∈ C
  · rw [if_pos t,if_pos t, if_pos t.1]
    cases x.nodes (x.m i) <;> rfl
  simp only [if_neg t]

theorem leafCell_le (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (i j : V) :
    (leafCell v C m x d i j).time ≤ 80 := by
  unfold leafCell
  refine (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (both_time ..).le fun _ => branch _ (n:=62) ?_ (by exact Nat.le_add_left 1 61)).trans (by decide)
  refine (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    twig_le _ (n:=38) (by exact Nat.le_add_left 1 37) ?_ (fun _ _ _ _ => Nat.le_add_left 1 37)).trans (by decide)
  intro R J
  simp only [bind_time,test_time,equal,Pulse.read,cell_time,fadd,fmul,ref_time]
  split <;> decide

def leafMat (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) := do
  let J ← leafMask v C x
  Rack.frame v C J (leafCell v C m x d)

theorem leafMat_val (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) :
    (leafMat v C m x d).val = leafBasis C m x d := by
  simp only [leafMat,bind_val,leafMask_val]
  exact Rack.frame_val v (leaf_ok C x d m) (leafCell_val v C m x d)

theorem leafMat_le (z : Scene P C x L) (v : Axis V) (h : V) (m : V → V)
    (d : Decision V K) :
    (leafMat v C m x d).time ≤ 1400*(v.len+1+Hunt.Code.pairs x.m C) := by
  simp only [leafMat,bind_time,leafMask_val]
  have := leafMask_le v C x
  have := Rack.frame_le v C (leaves C x) (leafCell_le v C m x d)
  have := leaf_size z h v
  omega


end
end FastLDMI.Grove.Code
