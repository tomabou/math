import FastLDMI.Grove.Nodes
import FastLDMI.Maintain.Code.Unroll

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

/-- A pass first prepares the pointer arrays. No update of the exterior matrix
    is done at this stage. The old exterior is retained by reference. -/
def hold (x : Store V K) (B : Matrix V V K) : Store V K :=
  ⟨⟨x.m,x.q,B⟩,x.nodes⟩

def assemble (m : V → V) (q : V → ℤ) (B : Matrix V V K) (a : V → Twig V K) := do
  let c ← ref m
  let f ← ref q
  let M ← ref B
  let b ← ref (Bed.mk c f M)
  let t ← ref a
  ref (Store.mk b t)

theorem assemble_val (m : V → V) (q : V → ℤ) (B : Matrix V V K) (a : V → Twig V K) :
    (assemble m q B a).val = ⟨⟨m,q,B⟩,a⟩ := rfl

theorem assemble_time (m : V → V) (q : V → ℤ) (B : Matrix V V K) (a : V → Twig V K) :
    (assemble m q B a).time = 11 := rfl

def labels (v : Axis V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) := do
  let s ← Pulse.join d u
  let t ← Pulse.join x s
  let j ← Pulse.join m t
  Pulse.eval (Arbor.Code.renumber v K) j

def prices (v : Axis V) (C : Finset V) (x : Store V K) (d : Decision V K) (u : ℤ) := do
  let s ← Pulse.join C x.q
  let t ← Pulse.join x.B s
  let j ← Pulse.join x.m t
  let a ← Pulse.join j d
  let p ← Pulse.join a u
  Pulse.eval (Motion.Code.updateQ v K) p

def skeleton (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (u : ℤ) := do
  let t ← labels v m x d u
  let y ← prices v C x d u
  let a ← nodes v C m x d u
  assemble t y x.B a

theorem skeleton_val (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (u : ℤ) :
    (skeleton v C m x d u).val = hold (layer C m x d u) x.B := by
  simp only [skeleton,bind_val,nodes_val,assemble_val]
  rfl

theorem skeleton_le (z : Scene P C x L) (v : Axis V) (h : V) (m : V → V)
    (d : Decision V K) (u : ℤ) :
    (skeleton v C m x d u).time ≤ 2600*(v.len+1+Hunt.Code.pairs x.m C) := by
  have b : (labels v m x d u).time ≤ 16+128*(v.len+1) := by
    refine (block (le_refl 4) fun _ => block (le_refl 4) fun _ =>
    block (le_refl 4) fun _ => eval_le ..).trans (by omega)
  have c : (prices v C x d u).time ≤ 26+256*(v.len+1) := by
    refine (block (le_refl 4) fun _ => block (le_refl 4) fun _ =>
    block (le_refl 4) fun _ => block (le_refl 4) fun _ =>
    block (le_refl 4) fun _ => eval_le ..).trans (by omega)
  exact (block b fun _ => block c fun _ => block (nodes_le z v h m d u) fun _ =>
    (assemble_time ..).le).trans (by omega)


end
end FastLDMI.Grove.Code
