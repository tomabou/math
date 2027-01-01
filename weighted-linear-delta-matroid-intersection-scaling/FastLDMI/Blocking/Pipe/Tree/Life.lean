import FastLDMI.Blocking.Pipe.Tree.Drain

/-! The forecast's advances, post-pivot restorations and search credits telescope along the stack. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {goal gain count calls time check work vol : ℕ} {c₁ : Archive.Context d K}

theorem Flow.life (f : Flow d.trail y y₁ m) (w : y₁.cursor ≤ d.capacity) :
    stockLife y (calls+1) = traffic y y₁ + stockLife y₁ calls := by
  have h := f.progress
  have v := f.monotone
  unfold stockLife traffic
  omega

theorem Flow.count_calls (f : Flow d.trail y y₁ m) (w : y₁.cursor ≤ d.capacity)
    (a : d.trail*calls ≤ 2*(d.capacity-y₁.cursor) + credit d.trail y₁.stack.path +
      2*d.trail*gain) :
    d.trail*(calls+1) ≤ 2*(d.capacity-y.cursor) + credit d.trail y.stack.path +
      2*d.trail*(gain+m) := by
  have h := f.money
  have v := f.monotone
  rw [mul_add,mul_one,mul_add]
  omega

theorem Flow.allow (f : Flow d.trail y y₁ m) (w : y₁.cursor ≤ d.capacity)
    (a : vol + c₁.frame.reserve ≤ c₀.frame.reserve + 5*(y₁.cursor-y.cursor)) :
    (vol+d.trail) + allowanceFor c₁ y₁ calls ≤ allowanceFor c₀ y (calls+1) := by
  have t := f.monotone
  simp only [allowanceFor,add_mul,one_mul]
  omega

theorem Flow.refresh (f : Flow d.trail y y₁ m) (w : y₁.cursor ≤ d.capacity) :
    refreshBudget d t (4*(calls+1)) (d.capacity-y.cursor) =
      refreshBudget d t 4 (y₁.cursor-y.cursor) +
      refreshBudget d t (4*calls) (d.capacity-y₁.cursor) := by
  have v := f.monotone
  rw [show d.capacity-y.cursor = (y₁.cursor-y.cursor)+(d.capacity-y₁.cursor) by omega]
  unfold refreshBudget
  ring

end
end FastLDMI.Blocking.Tree
