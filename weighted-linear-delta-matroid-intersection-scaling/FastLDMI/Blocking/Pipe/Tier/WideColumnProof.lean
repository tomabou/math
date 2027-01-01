import FastLDMI.Blocking.Pipe.Tier.WideColumn

/-! A padded product gives precisely the buffered columns, including all previous corrections. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

open Physical
open MM.Schur (eliminate)
namespace Shuttle
variable {x : Physical N K} {U : Finset (Fin N)} {A : Sq K N}

theorem columns_eq (p : MM.Schur.Good θ.wide) (u : Square N K) (o : 0 < k)
    (f : Fin k → Fin N) :
    (columns θ u f).value = Matrix.of fun i j => u.value j (f i) := by
  have v := o.trans_le (le_max_right u.pending.length k)
  simp only [columns,measured,MM.tabulate_uniform,Numeric.pack_value,thin_eq p v]
  ext j i
  simp only [Matrix.of_apply,Buffer.value,delta_eq,Matrix.mul_apply]
  apply congrArg (_+·)
  refine zeros (K:=K) (le_max_left u.pending.length k) _ _ ?_ ?_
  · intro t
    simp only [Matrix.of_apply,Fin.coe_castLE,dif_pos t.isLt,dif_pos (And.intro t.isLt j.isLt)]
  intro t h
  simp [not_lt.mpr h]

theorem columns_cost (q : Sharp θ N a C) (u : Square N K) (o : 0 < k)
    (t : k ≤ N) (h : u.pending.length ≤ N) (f : Fin k → Fin N) :
    (columns θ u f).cost ≤ 600*C*(N*a*max u.pending.length k) := by
  let m := max u.pending.length k
  have x : m ≤ N := max_le h t
  have p := le_max_left u.pending.length k
  have l := le_max_right u.pending.length k
  have v := o.trans_le l
  have w : Sweep.Price θ K m a C := q v x
  have y := Sweep.fee w x
  have r := length_time u.pending
  have s := pack_cost u.pending
  have b := Nat.mul_le_mul_right m x
  have j := Nat.le_mul_of_pos_right N v
  have z := (Nat.le_mul_of_pos_right (N*m) w.rate).trans (Nat.le_mul_of_pos_left _ w.fixed)
  have c := Nat.mul_le_mul_left N l
  simp only [columns,measured,MM.tabulate_uniform,thin_eq w.good v,MM.loopCost,callWith,
    fields,sendArgs,fetch1,pass1,store1,produce,returnArgs,test1,arith1]
  dsimp only [m] at *
  ring_nf at y b j z c ⊢
  omega

end Shuttle
end Wide

end
end FastLDMI.Blocking.Tree.Tier
