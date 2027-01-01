import FastLDMI.Blocking.Pipe.Scalar.PointerPass

/-! Charge the queue updates and failed-test bookkeeping to the same integer block budget. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}


namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

namespace Survey
variable {z : Survey n V W K}

theorem find_le (h : Cost z t δ) (q : Bins n) (k : ℕ) :
    (z.find k q).value.length ≤ (q (k+1)).length := by
  rw [find_eq h];exact List.length_filter_le ..

theorem find_cost (h : Cost z t δ) (q : Bins n) (k : ℕ) :
    ((z.find k q).cost+100*((q (k+1)).length+1))*z.group ≤
      376000*t*((q (k+1)).length+z.group) := by
  let m := (q (k+1)).length
  let a := rows n z.width k
  let f := check z.seed z.base z.group z.buffer z.aperture z.active a.value
  let y := batches z.group f (q (k+1))
  have v := check_rule h.rule h.large h.grouped z.buffer z.aperture z.active
    (rows n z.width k).value (clipped_size ..) h.rank
  have u : y.cost*z.group ≤ 250*(1500*t)*(m+z.group) := (batches_spec v (q (k+1))).2
  have w : a.cost ≤ 24*(z.width+1) := clipped_cost ..
  have e : (misses (q (k+1)) y.value).cost ≤ 30*(m+1) := misses_cost .. 
  let overhead := fields 7+arith1+fetch1+callWith 3+a.cost+callWith 3+callWith 2+
    (misses (q (k+1)) y.value).cost+produce 1+100*(m+1)
  have x : overhead ≤ 300*(z.width+1)*(m+1) := by
    have t₀ : overhead ≤ 300*(z.width+1)+300*m := by unfold overhead;scalar_charges
    exact t₀.trans (by nlinarith)
  have p := weighted h.grouped ((Nat.le_mul_of_pos_left _ h.large).trans h.rule.area)
    h.rule.area x
  have l : (z.find k q).cost+100*((q (k+1)).length+1) = overhead+y.cost := by
    unfold overhead y f a m find;dsimp only;ring
  rw [l,Nat.add_mul]
  refine (Nat.add_le_add p u).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem next_cost (h : Cost z t δ) (q : Bins n) (p : CursorMap n) (k : ℕ) :
    (z.pass (k+1) q p).cost*z.group ≤
      376000*t*((q (k+1)).length+z.group) + 
      (z.pass k (registerAt q k (z.find k q).value).value
        (retire k (z.find k q).value p).value).cost*z.group := by
  have a := registerAt_cost q k (z.find k q).value
  have b := retire_cost k (z.find k q).value p
  have e := find_le h q k
  refine le_trans ?_ (Nat.add_le_add_right (find_cost h q k) _)
  rw [← Nat.add_mul]
  refine Nat.mul_le_mul_right _ ?_
  simp only [pass];scalar_charges

end Survey

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
