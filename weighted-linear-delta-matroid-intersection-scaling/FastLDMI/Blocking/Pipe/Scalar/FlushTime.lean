import FastLDMI.Blocking.Pipe.Scalar.Flush

/-! The flush tariff pays for reading the linked pending list and gathering its panels as well as the multiplication and the final base writes. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

variable {u u' : Square m K} {ys : List (RankOne (Fin m) (Fin m) K)}

theorem flush_time (v : Permit θ N q C) (e : 0 < m) (d : m ≤ N)
    (y : u.pending.length ≤ 2*m) :
    (flush θ u).cost ≤ 500*C*(m*m+m*q*u.pending.length) := by
  have a := v.flush K e d y
  have b := pack_cost u.pending
  have h := Nat.le_mul_of_pos_left (m*m) v.charge
  have z := Nat.le_mul_of_pos_left (m*u.pending.length) v.charge
  have t := Nat.mul_le_mul_left C (Nat.mul_le_mul_right u.pending.length
    (Nat.le_mul_of_pos_right m v.root_pos))
  have l := Nat.le_mul_of_pos_left u.pending.length e
  have w := Nat.le_mul_of_pos_left m e
  simp only [flush,leftFactor,rightFactor,combine,MM.tabulate_uniform,MM.Bank.run_cost,
    MM.loopCost,fields,callWith,sendArgs,fetch1,pass1,arith1,produce,returnArgs,store1]
  ring_nf at a b h z t l w ⊢
  omega

def buffer (θ : MM.Kernels) (k : ℕ) (u : Square m K)
    (ys : List (RankOne (Fin m) (Fin m) K)) : Result (Square m K) :=
  let q := concat ys u.pending
  let t := lengthRun q.value
  let v := Buffer.mk u.base q.value
  let c := fields 2+callWith 2+q.cost+callWith 1+t.cost+produce 2+test1
  if k < t.value then
    let a := flush θ v
    ⟨a.value,c+callWith 2+a.cost+produce 1⟩
  else ⟨v,c+produce 1⟩

theorem buffer_case :
    (buffer θ k u ys).value =
    if k < (u.add ys).pending.length then (flush θ (u.add ys)).value else u.add ys := by
  simp only [buffer,Buffer.add,concat_value,length_value]
  split <;> rfl

theorem buffered (v : Permit θ N q C) (e : 0 < m)
    (h : (u.add ys).pending.length ≤ 2*m) :
    (buffer θ k u ys).value.value = (u.add ys).value ∧
      (buffer θ k u ys).value.pending.length ≤ k := by
  rw [buffer_case]
  split
  · rw [flush_access v e h,flush_value v e h];simp
  · exact ⟨rfl,by omega⟩

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
