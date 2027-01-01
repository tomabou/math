import FastLDMI.Blocking.Pipe.Tier.FootprintSize

/-! The short regime reserves a constant fraction of the local rank. A zero limit selects immediate payment. -/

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
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

def lengthCharge (π : Plan) (M : ℕ) := if π.limit = 0 then M else 0

structure Method (d : Curve.Sizes) (x : Curve.Schedule) (θ : MM.Kernels)
    (C : ℕ) (π : Plan) (M : ℕ) : Prop where
  budget : Budget d x θ C
  fast : Tall.Quick θ π.seed x.base d.capacity d.globalRank π.quarter C
  room : 16*π.limit ≤ d.localRank
  cap : M ≤ d.globalRank
  tier : π.limit = 0 ∨ M ≤ π.limit ∧ π.quarter ≤ d.localRank

theorem Method.wall (a : Method d x θ C π M) :
    d.side*d.side ≤ supportCost d + d.capacity*d.globalRank*(2*(d.localRank/2)+1) :=
  a.budget.allowance.spare.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem Method.reserve (a : Method d x θ C π M) (h : e.paid + n < π.limit) :
    n + 2*M ≤ 3*π.limit ∧ e.paid+n + 2*M ≤ 3*π.limit ∧
    M ≤ π.limit ∧ π.quarter ≤ d.localRank := by
  have := a.tier
  omega

theorem Method.funds (a : Method d x θ C π M) (h : π.limit ≤ e.paid+n) (s : Short e π) :
    e.load + (n+2*M) ≤ 7*(e.paid+n)+2*lengthCharge π M := by
  have := a.tier
  have := s.amount
  unfold lengthCharge
  split <;> omega

theorem Method.space (a : Method d x θ C π M) (h : e.load ≤ 4*π.limit) (n₀ : n ≤ 3*π.limit) :
    d.globalRank / 2 + e.load + n ≤ d.globalRank ∧
    d.localRank / 2 + e.load + n ≤ d.localRank := by
  have := a.room
  have := a.budget.rates.shape.rank
  omega


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
