import FastLDMI.Ground.Compute

/-! # Multiplying by a matrix supported on the physical pairs -/
open Matrix LDMI
open scoped Matrix
namespace FastLDMI.Ground.Code
open Polar Arbor Unroll Pulse
noncomputable section
variable {V J K : Type} [DecidableEq V] [Field K]
  {p m : V → V} {L : Matrix V V K}

def entry (v : Axis V) (p : V → V) (L : Matrix V V K) (B : Matrix V J K) (i : V) (j : J) :=
  do
  let a ← cell L i i
  let b ← cell B i j
  let c ← fmul a b
  let r ← read p i
  let u ← equal v r i
  let d ← test u (fun _ => ref 0) fun _ => do
    let x ← cell L i r
    let y ← cell B r j
    fmul x y
  fadd c d

def left (v : Axis V) (w : Axis J) (p : V → V) (L : Matrix V V K) (B : Matrix V J K) :=
  fill v w (entry v p L B)

theorem left_time (v : Axis V) (w : Axis J) (p : V → V)
    (L : Matrix V V K) (B : Matrix V J K) :
    (left v w p L B).time ≤ 6+v.len*(8+w.len*57) := by
  apply fill_time (n:=53)
  intro i j
  simp only [entry,bind_time,cell_time,Pulse.read,equal,test_time,ref_time,fmul,fadd]
  split <;> decide

theorem left_val [Fintype V] (v : Axis V) (w : Axis J) (u : Small p m)
    (l : LocalTo m L) (B : Matrix V J K) : (left v w p L B).val = L*B := by
  ext i j
  rw [u.row l]
  simp only [left,fill_val,of_apply,entry,bind_val,cell_val,Pulse.read,equal,test_val,
    decide_eq_true_eq,ref_val,fmul,fadd]

def right (v : Axis V) (w : Axis J) (p : V → V) (B : Matrix J V K) (L : Matrix V V K) :=
  do
  let H ← Pulse.flip v v L
  let Y ← Pulse.flip w v B
  let R ← left v w p H Y
  Pulse.flip v w R

theorem right_time (v : Axis V) (w : Axis J) (p : V → V)
    (B : Matrix J V K) (L : Matrix V V K) :
    (right v w p B L).time ≤ 100*(v.len+1)*(v.len+w.len+1) := by
  have a := flip_time v v L
  have b := flip_time w v B
  have c := left_time v w p Lᵀ Bᵀ
  have d := flip_time v w (left v w p Lᵀ Bᵀ).val
  simp only [right,bind_time,flip_val]; nlinarith

theorem right_val [Fintype V] (v : Axis V) (w : Axis J) (u : Small p m)
    (l : LocalTo m L) (B : Matrix J V K) : (right v w p B L).val = B*L := by
  simp only [right,bind_val,flip_val,left_val v w u l.tr,← transpose_mul,transpose_transpose]

def basis (v : Axis V) (p : V → V) (R A : Matrix V V K) := do
  let H ← Pulse.flip v v R
  let B ← fill v v fun i j => do
    let a ← cell A i j
    fneg a
  let T ← left v v p H B
  right v v p T R

theorem basis_time (v : Axis V) (p : V → V) (R A : Matrix V V K) :
    (basis v p R A).time ≤ 300*(v.len+1)^2 := by
  have a := flip_time v v R
  have b := fill_time v v (p:=fun i j => do let x ← cell A i j; fneg x) (n:=10)
    (fun _ _ => le_rfl)
  have c := left_time v v p Rᵀ (-A)
  have d := right_time v v p (left v v p Rᵀ (-A)).val R
  have h : (fill v v (fun i j => do let x ← cell A i j; fneg x)).val = -A := rfl
  simp only [basis,bind_time,flip_val,h]; nlinarith

theorem basis_formula [Fintype V] (v : Axis V) (u : Small p m)
    (l : LocalTo m L) (A : Matrix V V K) :
    (basis v p L A).val = Lᵀ * (-A) * L := by
  have h : (fill v v (fun i j => do let x ← cell A i j; fneg x)).val = -A := rfl
  rw [basis,bind_val,bind_val,bind_val,flip_val,h,left_val v v u l.tr,right_val v v u l]

theorem basis_val [Fintype V] (v : Axis V) (u : Small p m)
    (l : LocalTo m L) (A : Matrix V V K) :
    (basis v p L⁻¹ A).val = Table.inBasis L (-A) :=
  basis_formula v u l.inv A

end
end FastLDMI.Ground.Code
