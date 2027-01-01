import WLMI.Language.Direct

/-! # Charging for reading both tables and the weight vector

Even the initial change of representation is made by a paid pass
through the individual cells. No matrix is an atomic instruction.
-/
noncomputable section
namespace WLMI
open Twin Model Model.Log

variable {K : Type u} {r n : ℕ}

namespace Ingest

/-- Each row consists of n single-cell reads and n stores. -/
def row (a : Fin n → Value K) : Log (Value K) :=
  bind (fill n fun j => step fun _ => done (a j)) fun t => done (.array t)

def matrix (A : Tab K r n) : Log (Value K) :=
  bind (fill r fun i => step fun _ => row fun j => .field (A i j)) fun t => done (.array t)

def load (x : Input K r n) : Log (Value K) :=
  step fun _ => let A := x.1
  step fun _ => let q := x.2
  step fun _ => let B := q.1
  step fun _ => let w := q.2
  bind (matrix A) fun a =>
  bind (matrix B) fun b =>
  bind (row fun i => .real (w i)) fun c =>
  step fun _ => let bc := Value.prod b c
  step fun _ => done (.prod a bc)

theorem row_eval (a : Fin n → Value K) : (row a).eval = (.array a,1+n*4) := by
  simp [row,eval_bind,eval_fill,eval,tableRun,addCost]

theorem matrix_eval (A : Tab K r n) :
    (matrix A).eval = (.array fun i => .array fun j => .field (A i j),1+r*(5+n*4)) := by
  simp only [matrix,eval_bind,eval_fill,row_eval,eval,tableRun,addCost,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  congr 1
  ring

def time (r n : ℕ) := 9+2*r*(5+n*4)+n*4

theorem load_eval (x : Input K r n) : (load x).eval = (inputValue x,time r n) := by
  simp only [load,eval,eval_bind,row_eval,matrix_eval,addCost,inputValue,time]
  congr 1
  ring

theorem time_le (r n : ℕ) : time r n ≤ 31*max 1 n*max 1 r := by
  have hn : 1 ≤ max 1 n := le_max_left ..
  have hr : 1 ≤ max 1 r := le_max_left ..
  have he := Nat.mul_le_mul (le_max_right 1 n) (le_max_right 1 r)
  have hs := Nat.le_mul_of_pos_right (max 1 n) (show 0 < max 1 r from hr)
  have ht := Nat.le_mul_of_pos_left (max 1 r) (show 0 < max 1 n from hn)
  unfold time
  linarith [le_max_right 1 n,le_max_right 1 r]

end Ingest

namespace Twin

theorem drive_input [Field K] [DecidableEq K] (p : RawCode) (x : Input K r n) (w : p.1.Space) :
    drive p (inputValue x) w = steps p x w := rfl

end Twin
end WLMI
