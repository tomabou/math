import FastLDMI.Grove.Normals

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Hunt.Code
def updateNode (x : Store V K) (d : Decision V K) (u : ℤ) (g : V → K)
    (R : Matrix V V K) (c : V → Bool) (i : V) := do
  let t ← read x.nodes i
  let k ← read d.mode i
  let o ← sameKind K k .off
  test o (fun _ => ref t) (fun _ => do
    let b ← sameKind K k .pin
    test b (fun _ => do
      let a ← Pulse.join u t
      Pulse.eval (Arbor.Code.decrease V K) a) (fun _ => do
      let z ← read c i
      test z (fun _ => makeFork u d.row x.toBed x.nodes)
        (fun _ => growNode R g u t)))

theorem updateNode_val (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (u : ℤ) (i : V) :
    (updateNode x d u (Grove.row x d) (leafBasis C m x d) (mergers v x d).val i).val =
      node C m x d u i := by
  simp only [updateNode,bind_val,test_val,sameKind_val,Pulse.read,Pulse.join,Pulse.eval,
    ref_val,mergers_val,makeFork_val,growNode_val,node]
  cases e : d.mode i <;> simp [e]
  by_cases k : Many x d i
  · rw [if_pos ((mergers_val v x d i).mpr k),if_pos k]
  rw [if_neg (mt (mergers_val v x d i).mp k),if_neg k]

theorem updateNode_le (x : Store V K) (d : Decision V K) (u : ℤ) (g : V → K)
    (R : Matrix V V K) (c : V → Bool) (i : V) :
    (updateNode x d u g R c i).time ≤ 300 := by
  unfold updateNode
  refine (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (sameKind_le ..) fun _ => Grove.Code.branch _ (n:=280)
    (by rw [ref_time]; decide) ?_).trans (by decide)
  refine (block (sameKind_le ..) fun _ => Grove.Code.branch _ (n:=270)
    ?_ ?_).trans (by decide)
  · exact (block (le_refl 4) fun _ => eval_le ..).trans (by decide)
  · refine (block (le_refl 3) fun _ => Grove.Code.branch _ (n:=29)
      ?_ (growNode_le ..)).trans (by decide)
    rw [makeFork_time]; decide

def nodes (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (u : ℤ) := do
  let b ← mergers v x d
  let g ← normals v x d
  let R ← leafMat v C m x d
  tab v (updateNode x d u g R b)

theorem nodes_val (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (u : ℤ) :
    (nodes v C m x d u).val = node C m x d u := by
  simp only [nodes,bind_val,normals_val,leafMat_val,tab_val]
  exact funext (updateNode_val v C m x d u)

theorem nodes_le (z : Scene P C x L) (v : Axis V) (h : V) (m : V → V)
    (d : Decision V K) (u : ℤ) :
    (nodes v C m x d u).time ≤ 2100*(v.len+1+pairs x.m C) := by
  exact (block (mergers_le v x d) fun _ => block (normals_le v x d) fun _ =>
    block (leafMat_le z v h m d) fun _ =>
    tab_le v (updateNode_le x d u _ _ _)).trans (by omega)


end
end FastLDMI.Grove.Code
