import FastLDMI.Blocking.Pipe.Tier.ColumnsBill

/-! Apply the selector entries and extraction signs using three scalar loops. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}


namespace Tall
variable {u : Square N K} {E : MM.Seed} {f : Fin k → Fin N} {c₀ : ℕ}
  {x : Physical N K} {s : Latch (Fin N)} {p : ℕ} {m₀ : Flags N}

open Physical
def gather (E : MM.Seed) (b a : ℕ) (x : Physical N K) (f : Fin k → Fin N) :
    Result (MM.Schur.Parts K N k) :=
  let u := transpose x.table
  let l := columns E b a x.table f
  let r := columns E b a u.value f
  let d := tabulate (Bound.given k) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk (l.value j (f i)) (3*fetch1)))
  let w := tabulate (Bound.given N) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk (l.value j i + if i=f j then 1 else 0) (3*fetch1+test1+pass1+arith1)))
  let z := tabulate (Bound.given k) (fun i => tabulate (Bound.given N) (fun j =>
    Result.mk (x.coeff (f i) j - r.value i j) (5*fetch1+arith1)))
  ⟨(Matrix.of d.value,Matrix.of w.value,Matrix.of z.value),
    fields 2+callWith 1+u.cost+2*callWith 5+l.cost+r.cost+
      3*callWith 2+d.cost+w.cost+z.cost+produce 3⟩

theorem transposed (x : Physical N K) (h : x.table.pending.length ≤ q) :
    (transpose x.table).value.pending.length ≤ q := (transpose_ok _).1.trans_le h

theorem gather_value (v : Quick θ E b N q a C) (h : x.table.pending.length ≤ q)
    (f : Fin k → Fin N) :
    (gather E b a x f).value = (x.coreAt f,x.leftAt f,x.rightAt f) := by
  simp only [gather,values v h,values v (transposed x h),(transpose_ok _).2,
    Matrix.of_apply,MM.tabulate_uniform]
  rfl

theorem q_le (v : Quick θ E b N q a C) : q ≤ N :=
  (Nat.le_mul_of_pos_right q v.full.root_pos).trans v.full.root.le

theorem gather_time (v : Quick θ E b N q a C) (h : x.table.pending.length ≤ q)
    (l : k ≤ N) (f : Fin k → Fin N) :
    (gather E b a x f).cost ≤ 465000*C*(N*(q+a*k)) := by
  have w := tall v h f
  have y := tall v (transposed x h) f
  have z := transpose_cost x.table
  have o := q_le v
  have i := v.full.positive
  have t := Nat.mul_le_mul_right k l
  have u := (Nat.le_mul_of_pos_right N v.full.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.full.charge)
  have s := (Nat.le_mul_of_pos_right (N*k) v.half.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.full.charge)
  simp only [gather,MM.tabulate_uniform,MM.loopCost,callWith,fields,sendArgs,
    fetch1,pass1,store1,produce,returnArgs,test1,arith1]
  ring_nf at w y t u s ⊢
  omega


end Tall

end
end FastLDMI.Blocking.Tree.Tier
