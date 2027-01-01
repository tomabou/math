import FastLDMI.Grove.Skeleton
import FastLDMI.Motion.Code.Update

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def rate (v : Axis V) (d : Decision V K) (i : V) := do
  let h ← read d.group i
  let c ← equal v h i
  test c (fun _ => ref (0:K)) (fun _ => read d.row i)

theorem rate_val (v : Axis V) (d : Decision V K) (i : V) :
    (rate v d i).val = d.rate i := by
  simp only [rate,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,ref_val,Decision.rate]

theorem rate_le (v : Axis V) (d : Decision V K) (i : V) :
    (rate v d i).time ≤ 13 := by
  simp only [rate,bind_time,Pulse.read,equal,test_time,ref_time]
  split <;> decide

def resolve (v : Axis V) (d : Decision V K) (f : V → K) :=
  tab v fun i => do
    let h ← read d.group i
    let x ← read f i
    let y ← read f h
    let a ← rate v d i
    let z ← fmul a y
    fsub x z

theorem resolve_val (v : Axis V) (d : Decision V K) (f : V → K) :
    (resolve v d f).val = f ᵥ* d.back := by
  funext i
  simp only [resolve,bind_val,tab_val,Pulse.read,rate_val,fmul,fsub,vecMul,Decision.entry]
  rw [dotProduct_comm, Decision.column,Scan.col,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    Star.unit_dot,Star.unit_dot]

theorem resolve_le (v : Axis V) (d : Decision V K) (f : V → K) :
    (resolve v d f).time ≤ 4+v.len*40 := by
  apply tab_le (n:=36)
  intro i
  exact (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (le_refl 3) fun _ => block (rate_le ..) fun _ =>
    block (le_refl 3) fun _ => le_refl 3).trans (by decide)

def transfer (v : Axis V) (d : Decision V K) (o : V → V → Pulse K)
    (i j : V) := do
  let a ← read d.group i
  let b ← read d.group j
  let s ← rate v d i
  let t ← rate v d j
  let x ← o i j
  let y ← o i b
  let z ← o a j
  let w ← o a b
  let u ← fmul t y
  let c ← fsub x u
  let r ← fmul t w
  let e ← fsub z r
  let f ← fmul s e
  fsub c f

variable {o : V → V → Pulse K} {n : ℕ}

theorem transfer_val (v : Axis V) (d : Decision V K) (g : ∀ i j, (o i j).val = M i j)
    (i j : V) : (transfer v d o i j).val = d.transformed M i j := by
  simp only [transfer,bind_val,Pulse.read,rate_val,g,fmul,fsub,Motion.Code.sparse]

theorem transfer_le (v : Axis V) (d : Decision V K) (g : ∀ i j, (o i j).time ≤ n)
    (i j : V) : (transfer v d o i j).time ≤ 64+4*n := by
  unfold transfer
  exact (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (rate_le ..) fun _ => block (rate_le ..) fun _ =>
    block (g ..) fun _ => block (g ..) fun _ => block (g ..) fun _ => block (g ..) fun _ =>
    block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (le_refl 3) fun _ => le_refl 3).trans (by omega)


end
end FastLDMI.Grove.Code
