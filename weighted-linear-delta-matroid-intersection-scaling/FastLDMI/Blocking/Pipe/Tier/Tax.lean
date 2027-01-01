import FastLDMI.Blocking.Pipe.Tier.AwardCost

/-! A successful answer is charged by its occupied support, the fee mask and the number of fresh labels. -/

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

def tax (d : Curve.Sizes) (C toll gain fee count elapsed : ℕ) :=
  200*coin d C*(d.globalRank*((1+toll)*gain+fee)+d.localRank*(count+elapsed)) +
    2*tariff d C*gain

theorem tax_paid (d : Curve.Sizes) (C M n t c : ℕ) :
    payment d C M n t c + 2000*C*(d.capacity*d.globalRank*n) ≤
    tax d C M 1 n t c := by
  unfold tax payment coin
  ring_nf
  omega

theorem repair_cost (a : Budget d x θ C)
    (v : h ≤ n+2*d.globalRank) (u : b ≤ d.capacity) :
    Work.rate C k d.capacity d.globalRank h*b ≤
    3*repairFee C k d.capacity*b + 2000*C*(d.capacity*d.globalRank*n) := by
  have q := a.rates.exactRanks.half
  have r : d.globalRank ≤ d.capacity :=
    (Nat.le_mul_of_pos_right _ a.permit.root_pos).trans q.le
  have v₀ := Nat.mul_le_mul_left (C*d.globalRank*b) v
  have x₀ := Nat.mul_le_mul_left (C*b) q.le
  have y₀ := Nat.mul_le_mul_left (C*b) r
  have z₀ := Nat.mul_le_mul_left (C*d.globalRank*n) u
  unfold Work.rate repairFee
  ring_nf at v₀ x₀ y₀ z₀ ⊢
  omega

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
