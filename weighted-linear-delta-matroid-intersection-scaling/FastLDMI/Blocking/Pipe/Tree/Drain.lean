import FastLDMI.Blocking.Pipe.Tree.CurrentCharge

/-! A residual bound measured by the remaining clock range and stack reserve. -/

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

def stockLife (y : Chest d K) (calls : ℕ) :=
  (d.capacity-y.cursor) + reserve y.stack.path + calls

def allowanceFor (c : Archive.Context d K) (y : Chest d K) (calls : ℕ) :=
  c.frame.reserve + 5*(d.capacity-y.cursor) + calls*d.trail

def balance (C k L : ℕ) (y : Chest d K) (calls check work gain count : ℕ) :=
  L + finalRate d.capacity C + cash C y + check + work + costByCall d.capacity * calls +
    volumePrice C k d.capacity * stockLife y calls +
    costByWin d C * gain + costByLabel d C * count

structure Drain (x : Curve.Schedule) (C k L : ℕ) (y : Chest d K)
    (c : Archive.Context d K) (time gain count : ℕ) : Prop where
  pays : ∃ j check work,
    d.trail*j ≤ 2*(d.capacity-y.cursor) + credit d.trail y.stack.path + 2*d.trail*gain ∧
    time ≤ balance C k L y j check work gain count ∧
    check*meterScale d ≤ refreshBudget d (checkCost x C) (4*j) (d.capacity-y.cursor) +
      cacheValue x C y ∧
    work*d.bulk ≤ costBySlot d x C * allowanceFor c y j

theorem Drain.last (h : time+200 ≤ L+finalRate d.capacity C) :
    Drain x C k L y c₀ (settleTime time) gain count := by
  refine ⟨⟨0,0,0,?_,?_,?_,?_⟩⟩
  · simp
  · unfold settleTime poll balance
    scalar_charges
  · simp
  · simp

end
end FastLDMI.Blocking.Tree
