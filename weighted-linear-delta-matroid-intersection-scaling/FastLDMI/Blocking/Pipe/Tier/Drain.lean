import FastLDMI.Blocking.Pipe.Tier.Campaign

/-! A campaign has separate accounts for checked columns, diagonal work, and physical pivots. -/

namespace FastLDMI.Blocking.Tree.Tier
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
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

variable {gain fee count calls time check work vol : ℕ}

def bill (C k L M : ℕ) (Y : State d K) (calls check work gain fee count : ℕ) :=
  L + finalRate d.capacity C + cash C Y + check + work + costByCall d.capacity*calls +
    3*volumePrice C k d.capacity*stockLife Y.node calls +
    tax d C M gain fee count (d.capacity-Y.node.cursor)

structure Drain (x : Curve.Schedule) (C k L M : ℕ) (Y : State d K)
    (c : Archive.Context d K) (time gain fee count : ℕ) : Prop where
  pays : ∃ j check work,
    d.trail*j ≤ 2*(d.capacity-Y.node.cursor) + credit d.trail Y.node.stack.path + 2*d.trail*gain ∧
    time ≤ bill C k L M Y j check work gain fee count ∧
    check*meterScale d ≤ refreshBudget d (checkCost x C) (4*j) (d.capacity-Y.node.cursor) +
      cacheValue x C Y.node ∧
    work*d.bulk ≤ costBySlot d x C * allowanceFor c Y.node j

theorem Drain.last (h : time+200 ≤ L+finalRate d.capacity C) :
    Drain x C k L M Y c₀ (settleTime time) gain fee count := by
  refine ⟨⟨0,0,0,?_,?_,?_,?_⟩⟩
  · simp
  · unfold settleTime poll bill
    scalar_charges
  · simp
  · simp

theorem split_tax (d : Curve.Sizes) (C M gain m n fee h count a b : ℕ) :
    tax d C M (gain+m) (n+fee) (h+count) (a+b) =
      tax d C M m n h a + tax d C M gain fee count b := by
  unfold tax
  ring

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
