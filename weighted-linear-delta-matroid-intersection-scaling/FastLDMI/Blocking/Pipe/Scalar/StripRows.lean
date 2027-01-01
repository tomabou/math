import FastLDMI.Blocking.Pipe.Scalar.CheckRule

/-! The row list for one pointer block is assembled in time proportional to its width, including the clipped final block. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

def chunkIndex (w : ℕ) (i : Fin n) := i.val / w

def clipped (n lo : ℕ) : ℕ → Result (List (Fin n))
  | 0 => ⟨[],test1+produce 1⟩
  | r+1 =>
    let t := clipped n lo r
    let x := lo+r
    let c := test1+arith1+callWith 3+t.cost+arith1+test1+produce 1
    if h : x < n then ⟨⟨x,h⟩::t.value,c+push1⟩ else ⟨t.value,c⟩

theorem clipped_cost (n lo r : ℕ) : (clipped n lo r).cost ≤ 24*(r+1) := by
  induction r with
  | zero => simp only [clipped];scalar_charges
  | succ r ih => simp only [clipped];split <;> scalar_charges

theorem clipped_size (n lo r : ℕ) : (clipped n lo r).value.length ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    simp only [clipped]
    split <;> simp only [List.length_cons] <;> omega

theorem clipped_mem (i : Fin n) (lo r : ℕ) :
    i ∈ (clipped n lo r).value ↔ lo ≤ i.val ∧ i.val < lo+r := by
  induction r with
  | zero => simp [clipped]
  | succ r ih =>
    simp only [clipped]
    split <;> simp only [List.mem_cons,ih,Fin.ext_iff] <;> omega

def rows (n w j : ℕ) := clipped n (w*j) w

theorem rows_mem {w : ℕ} (h : 0 < w) (i : Fin n) (j : ℕ) :
    i ∈ (rows n w j).value ↔ chunkIndex w i = j := by
  rw [rows,clipped_mem,chunkIndex,Nat.div_eq_iff h,Nat.mul_comm w]
  omega

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
