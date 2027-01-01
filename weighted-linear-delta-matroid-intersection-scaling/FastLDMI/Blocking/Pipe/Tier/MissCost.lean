import FastLDMI.Blocking.Pipe.Tier.CompleteWin

/-! A rejected path incurs only actual elapsed time, stack activity and diagonal page work. -/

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

theorem miss_charge (h : Consumption x C m₀ m₁ t b k 0 0)
    (u : Wall.capital C d.capacity d.globalRank m₁.cache =
      Wall.capital C d.capacity d.globalRank m₀.cache) :
    Combine.Invoice x C m₀ m₁ t b k := by
  obtain ⟨j,m,v,e,f⟩ := h.charged
  exact ⟨j,m,by omega,e,f⟩

theorem miss_cost {prep ansTime cropTime trunc past price labels : ℕ}
    (a : t ≤ costRate k d.capacity * (past+1))
    (b : prep ≤ 600*d.capacity + 300)
    (u : past+1 ≤ price)
    (j : missTime cropTime ≤ trunc+600*d.capacity+300)
    (p : past = n-m)
    (e₀ : m ≤ n) (e : Label d) (M C : ℕ) :
    shiftCost t prep ansTime (missCost cropTime)+balance d C e n ≤
      (ansTime+trunc+1000*d.capacity) + balance d C e m +
      3*volumePrice C k d.capacity*price + tax d C M 0 labels 0 past := by
  have z := price_split (C:=C) (k:=k) (N:=d.capacity) (j:=0) (by omega : 0 < price)
    u (by omega)
  rw [Nat.mul_assoc 3 (volumePrice ..)]
  have v := elapsed e₀ e.first (coin d C*d.localRank)
  have w := elapsed e₀ e.last (coin d C*d.localRank)
  have y : balance d C e n ≤ balance d C e m + tax d C M 0 labels 0 past := by
    unfold balance tax
    rw [p]
    ring_nf at v w ⊢
    omega
  unfold shiftCost missCost
  scalar_charges

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
