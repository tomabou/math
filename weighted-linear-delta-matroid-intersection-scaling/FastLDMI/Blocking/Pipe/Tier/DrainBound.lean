import FastLDMI.Blocking.Pipe.Tier.TaxBound

/-! Comparison of a campaign with the ordinary controller using only retained exit fees. -/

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

theorem Drain.bound (a : Budget d x θ C) (z : EmptyCredit C Y.node c₀)
    (z₀ : cash C Y = 0) (g : gain ≤ d.successes) (p : Tolerable d M gain)
    (v : count ≤ d.capacity) (w : space Y.node ≤ d.capacity)
    (b : Drain x C k L M Y c₀ time gain fee count) :
    time ≤ 1000000*(L + campaignFee d x C k + costByLabel d C * fee) := by
  obtain ⟨calls,c,u,h,t,e,q⟩ := b.pays
  obtain ⟨l,r,m⟩ := periods_bound a.rates.shape h g
  have b₀ := work_bound a.rates z.old l q
  have b₁ := check_bound a.rates z.blank r e
  have b₂ := Nat.mul_le_mul_left (costByCall d.capacity) m
  have p₀ : stockLife Y.node calls ≤ 7*d.capacity := by unfold stockLife;unfold space at w;omega
  have b₃ := Nat.mul_le_mul_left (volumePrice C k d.capacity) p₀
  have b₄ := tax_bound a g p v (Nat.sub_le d.capacity Y.node.cursor) fee
  rw [bill,z₀,Nat.mul_assoc 3 (volumePrice ..)] at t
  unfold campaignFee
  omega

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
