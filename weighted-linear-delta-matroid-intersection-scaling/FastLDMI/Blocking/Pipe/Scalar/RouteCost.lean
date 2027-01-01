import FastLDMI.Blocking.Pipe.Scalar.RouteBins

/-! One slab charge for DP7. Its variable part telescopes against the monotone cursor balances. -/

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

theorem stage_overhead (h : Cost z t δ) (e : n ≤ z.width*k) (r : 0 < k)
    (jobs : Finset (Fin n)) (p : CursorMap n) :
    (callWith 3+(enqueue jobs p k).cost+callWith 4+produce 1+5)*z.group ≤
      500*t*(k*z.group) := by
  have a := enqueue_cost jobs p k
  have y := (Nat.le_mul_of_pos_right z.width h.grouped).trans h.rule.area
  have g := e.trans (Nat.mul_le_mul_right _ y)
  have w := Nat.le_mul_of_pos_left k h.rule.work
  rw [← Nat.mul_assoc, Nat.mul_assoc 500 t k]
  refine Nat.mul_le_mul_right _ ?_
  scalar_charges

theorem run_cost (h : Cost z t δ) (e : n ≤ z.width*k) (r : 0 < k) 
    (jobs : Finset (Fin n)) (p : CursorMap n) :
    (z.run jobs p k).cost*z.group+376000*t*credits jobs (z.run jobs p k).value ≤
      376000*t*(credits jobs p + jobs.card) + 376500*t*(k*z.group) := by
  let a := enqueue jobs p k
  let u := z.pass k a.value p
  have m : u.cost*z.group+376000*t*credits jobs u.value ≤
      376000*t*(potential jobs p k + k*z.group)+5*z.group := pass_cost h (enqueue_ok ..)
  have b := stage_overhead h e r jobs p
  have w := Nat.mul_le_mul_left (376000*t) (potential_le jobs p k)
  change (callWith 3+a.cost+callWith 4+u.cost+produce 1)*z.group+
    376000*t*credits jobs u.value ≤ _
  change (callWith 3+a.cost+callWith 4+produce 1+5)*z.group ≤ _ at b
  have d : 376500*t*(k*z.group) = 376000*t*(k*z.group)+500*t*(k*z.group) := by ring
  rw [d]
  rw [Nat.mul_add] at m
  simp only [Nat.add_mul] at b ⊢
  omega

end Survey

def survey (x : Curve.Schedule) (d : Curve.Sizes) (u : Buffer V W K)
    (a : Aperture n V W) (loc : Fin n → Bool) :=
  Survey.mk x.seeds.pointers x.base d.group d.trail u a loc

theorem priced (h : Rates x C d) (u : Buffer V W K) (a : Aperture n V W)
    (loc : Fin n → Bool) (r : u.pending.length ≤ d.globalRank) :
    (survey x d u a loc).Cost (checkCost x C) d.globalRank :=
  ⟨h.pointers.ticket,by
    change 0 < d.group
    rw [← h.shape.batch]
    exact Nat.mul_pos h.shape.positive h.shape.top,positive_trail h.shape,r⟩

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
