import FastLDMI.Leap.Rise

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

open Grove.Code
def pack (v : Axis V) (x t : Store V K) (d : Decision V K) (f : V → K) := do
  let w ← Grove.Code.clear v t
  let a ← idle v t
  let z ← assemble t.m t.q x.B w.2
  let g ← applySignal v f d a w.1
  finish z g d a w.1

def outcome (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ) : Result V K :=
    ⟨soar C x h f u,signal C x h f u,sweep x h f,
      neutral (raised C x h f u),Prune.shear univ (raised C x h f u)⟩

theorem clear_all (v : Axis V) (x : Store V K) :
    (Grove.Code.clear v x).val = (Prune.shear univ x,Prune.record univ x) :=
  Grove.Code.clear_val v x x.B

theorem pack_val (z : Scene P C x L) (r : Whole C x)
    (v : Axis V) (h : V) (f : V → K) (u : ℤ) :
    (pack v x (raised C x h f u) (sweep x h f) f).val = outcome C x h f u := by
  simp only [pack,bind_val,clear_all,idle_val,assemble_val,applySignal_val,
    neutral_back,vecMul_one,finish_val]
  let y := raised C x h f u
  have a : x.B = (Prune.shear univ y).transformed y.B := by
    change x.B = (Prune.shear univ y).transformed x.B
    rw [zero z r,Decision.transformed,Matrix.mul_zero,Matrix.zero_mul]
  exact congrArg (fun B => Result.mk (Store.mk ⟨y.m,y.q,B⟩ (Prune.record univ y))
    (signal C x h f u) (sweep x h f) (neutral y) (Prune.shear univ y)) a

theorem pack_le (v : Axis V) (x t : Store V K) (d : Decision V K) (f : V → K) :
    (pack v x t d f).time ≤ 2100*(v.len+1) := by
  exact (block (Grove.Code.clear_le ..) fun _ => block (idle_le ..) fun _ =>
    block (assemble_time ..).le fun _ => block (applySignal_le ..) fun _ =>
    (finish_time ..).le).trans (by omega)

def jump (v : Axis V) (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ) := do
  let d ← fan v x h f
  let y ← middle v C x d h u
  pack v x y d f

theorem jump_val (z : Scene P C x L) (r : Whole C x)
    (v : Axis V) (h : V) (f : V → K) (u : ℤ) :
    (jump v C x h f u).val = outcome C x h f u := by
  rw [jump,bind_val,fan_val,bind_val,middle_val,pack_val z r]

theorem jump_le (v : Axis V) (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ) :
    (jump v C x h f u).time ≤ 2500*(v.len+1) := by
  exact (block (fan_le ..) fun _ => block (middle_le ..) fun _ =>
    pack_le ..).trans (by omega)


end
end FastLDMI.Leap.Code
