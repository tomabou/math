import FastLDMI.Blocking.Pipe.Tier.CampaignProof

/-! The rank toll and elapsed columns fit in the original square-root allowance. -/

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

def Tolerable (d : Curve.Sizes) (M G : ℕ) :=
  M*G ≤ d.globalRank*d.localRank

theorem tax_bound (a : Budget d x θ C) (u : gain ≤ d.successes) (p : Tolerable d M gain)
    (v : count ≤ d.capacity) (w : n ≤ d.capacity) (fee : ℕ) :
    tax d C M gain fee count n ≤
      1000000*(2000*C*(d.capacity*d.capacity*d.localRank) + costByLabel d C * fee) := by
  have b := a.rates.shape
  have t := Nat.mul_le_mul_left C ((Nat.mul_le_mul_left _ u).trans a.allowance.total)
  have l : gain ≤ d.globalRank*d.localRank :=
    u.trans (a.rates.exactRanks.square.ge.trans (Nat.mul_le_mul_right _ b.rank))
  have j : d.globalRank*(d.globalRank*d.localRank) = d.capacity*d.localRank := by
    rw [←mul_assoc,a.rates.exactRanks.half]
  have f := Nat.mul_le_mul_left (C*d.capacity) ((Nat.mul_le_mul_left _ l).trans j.le)
  have e := Nat.mul_le_mul_left (C*d.capacity) ((Nat.mul_le_mul_left _ p).trans j.le)
  have c := Nat.mul_le_mul_left (C*d.capacity*d.localRank) v
  have x := Nat.mul_le_mul_left (C*d.capacity*d.localRank) w
  unfold tax coin tariff costByLabel
  ring_nf at t f e c x ⊢
  omega

theorem Tolerable.mono (u : Tolerable d M G) (v : gain ≤ G) : Tolerable d M gain :=
  (Nat.mul_le_mul_left M v).trans u

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
