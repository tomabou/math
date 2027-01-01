import FastLDMI.Hunt.Scalar
import FastLDMI.Scan.Code.Contact

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

def cell (o : V → V → Pulse K) (i j b : V) (a : K) := do
  let x ← o j i
  let y ← o j b
  let z ← fmul a y
  fsub x z

def row (o : V → V → Pulse K) (f : V → K) (s : State V K) (a : Option V) (j : V) :=
  Pulse.cases a (fun _ => Pulse.read f j) (fun i => do
    let b ← ref s.side
    let k ← read b i
    let r ← ref s.coeff
    let y ← read r i
    cell o i j k y)

def ratio (o : V → V → Pulse K) (f : V → K) (s : State V K) (i : V) := do
  let t ← ref s.tag
  let j ← read t i
  let a ← parent s i
  let x ← row o f s a i
  let y ← row o f s a j
  let z ← finv y
  fmul x z

def hit (o : V → V → Pulse K) (f : V → K) (s : State V K) (i : V) (a : Option V) := do
  let t ← ref s.tag
  let j ← read t i
  let z ← ratio o f s i
  let x ← row o f s a i
  let y ← row o f s a j
  let b ← fmul z y
  fsub x b

def outside (d : Axis V) (s : State V K) (i : V) (a : Option V) :=
  Pulse.cases a (fun _ => ref true) (fun j => do
    let t ← ref s.tag
    let x ← read t j
    let y ← read t i
    let z ← equal d x y
    Pulse.neg z)

def clash (d : Axis V) (o : V → V → Pulse K) (f : V → K)
    (s : State V K) (i : V) (a : Option V) := do
  let r ← rank s a
  let k ← lt 0 r
  let b ← outside d s i a
  let x ← hit o f s i a
  let z ← fzero x
  let n ← Pulse.neg z
  let m ← both b n
  both k m

theorem outside_val (d : Axis V) (s : State V K) (i : V) (a : Option V) :
    (outside d s i a).val ↔ s.outside i a := by
  cases a <;> simp [outside,Pulse.cases,State.outside,neg_val,Pulse.read,equal]

theorem outside_le (d : Axis V) (s : State V K) (i : V) (a : Option V) :
    (outside d s i a).time ≤ 22 := by
  cases a <;> simp [outside,Pulse.cases,Pulse.neg,test_time,Pulse.read,equal]

namespace Reads
variable (g : Reads D o)
include g
theorem cell_val (i j b : V) (a : K) : (cell o i j b a).val = (D.B *ᵥ col i b a) j := by
  simp only [cell,bind_val,g.val,fmul,fsub,Machine.Code.col_cell]

theorem cell_le (i j b : V) (a : K) : (cell o i j b a).time ≤ 521 := by
  simp only [cell,bind_time,fmul,fsub]
  have := g.time j i; have := g.time j b; omega

theorem row_val (s : State V K) (a : Option V) (j : V) :
    (row o D.c s a j).val = s.row D a j := by
  cases a with
  | none => rfl
  | some i => exact g.cell_val i j _ _

theorem row_le (f : V → K) (s : State V K) (a : Option V) (j : V) :
    (row o f s a j).time ≤ 536 := by
  cases a with
  | none => exact Nat.le_of_ble_eq_true rfl
  | some i =>
    simp only [row,Pulse.cases,bind_time,ref_time,Pulse.read,ref_val]
    have := g.cell_le i j (s.side i) (s.coeff i); omega

theorem ratio_val (s : State V K) (i : V) :
    (ratio o D.c s i).val = s.ratio D i := by
  simp only [ratio,bind_val,g.row_val,ref_val,parent_val,Pulse.read,finv_val,fmul,State.ratio,
    div_eq_mul_inv]

theorem ratio_le (f : V → K) (s : State V K) (i : V) :
    (ratio o f s i).time ≤ 1120 := by
  unfold ratio
  refine (local_block fun _ => block (le_refl 3) fun _ =>
    block (parent_time _ _).le fun _ => block (g.row_le _ _ _ _) fun _ =>
    block (g.row_le _ _ _ _) fun _ => block (finv_le _) fun _ => le_refl 3).trans ?_
  decide

theorem hit_val (s : State V K) (i : V) (a : Option V) :
    (hit o D.c s i a).val = s.hit D i a := by
  simp only [hit,bind_val,Pulse.read,ref_val,g.row_val,g.ratio_val,fmul,fsub,State.hit,State.trial_dot]

theorem hit_le (f : V → K) (s : State V K) (i : V) (a : Option V) :
    (hit o f s i a).time ≤ 2240 := by
  unfold hit
  refine (local_block fun _ => block (le_refl 3) fun _ => block (g.ratio_le _ _ _) fun _ =>
    block (g.row_le _ _ _ _) fun _ => block (g.row_le _ _ _ _) fun _ => le_refl 7).trans ?_
  decide

theorem clash_val (d : Axis V) (s : State V K) (i : V) (a : Option V) :
    (clash d o D.c s i a).val ↔ s.clash D i a := by
  simp only [clash,bind_val,both_val,outside_val,rank_val,g.hit_val,neg_val,lt,fzero,
    decide_eq_true_eq,State.clash,State.known,ne_eq]

theorem clash_le (d : Axis V) (f : V → K) (s : State V K) (i : V) (a : Option V) :
    (clash d o f s i a).time ≤ 2304 := by
  simp only [clash,bind_time,both,Pulse.neg,test_time,ref_time,ite_self,lt,fzero]
  have := outside_le d s i a; have := rank_le s a; have := g.hit_le f s i a; omega
end Reads


end
end FastLDMI.Hunt.Code
