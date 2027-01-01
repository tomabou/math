import FastLDMI.Grove.Skeleton

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def separate (v : Axis V) (x : Store V K) := do
  let t ← Pulse.eval (Arbor.Code.scatterAll v K) x
  let a ← Pulse.eval (Arbor.Code.restoreAll v K) x
  assemble t x.q x.B a

theorem separate_val (v : Axis V) (x : Store V K) (B : Matrix V V K) :
    (separate v (hold x B)).val = hold (release x) B := rfl

theorem separate_le (v : Axis V) (x : Store V K) :
    (separate v x).time ≤ 1040*(v.len+1) := by
  exact (block (eval_le ..) fun _ => block (eval_le ..) fun _ =>
    (assemble_time ..).le).trans (by omega)

def allBits (v : Axis V) := mask v fun _ => ref true

theorem allBits_val (v : Axis V) : (allBits v).val = univ := by
  ext i; simp [allBits,mask_val,Axis.mem_bits]

theorem allBits_le (v : Axis V) : (allBits v).time ≤ 4+v.len*5 :=
  mask_le v (n:=1) fun _ => le_rfl

def clear (v : Axis V) (x : Store V K) := do
  let H ← allBits v
  let w ← Pulse.join H x
  let a ← Pulse.eval (Prune.Code.axes v K) w
  let z ← Pulse.eval (Prune.Code.branches v K) w
  Pulse.join a z

theorem clear_val (v : Axis V) (x : Store V K) (B : Matrix V V K) :
    (clear v (hold x B)).val = (Prune.shear univ x,Prune.record univ x) := by
  simp only [clear,bind_val,allBits_val]
  rfl

theorem clear_le (v : Axis V) (x : Store V K) :
    (clear v x).time ≤ 1870*(v.len+1) := by
  exact (block (allBits_le v) fun _ => block (le_refl 4) fun _ =>
    block (eval_le ..) fun _ => block (eval_le ..) fun _ =>
    le_refl 4).trans (by omega)


end
end FastLDMI.Grove.Code
