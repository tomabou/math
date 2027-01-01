import FastLDMI.Blocking.Pipe.Wide.Promotion

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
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
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} {r : ℕ} {z₂ : Physical d.capacity K}
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}

def billRate (C k N r w : ℕ) :=
  3*volumePrice C k N + 2000*C*r*(w+4)

def Slots.flowRate (edge : Slots) (C k w : ℕ) :=
  billRate C k edge.area.capacity edge.root w

theorem replay_rate {jobs price : ℕ} (u : h ≤ w) (b : jobs ≤ price) :
    Work.rate C k N r h * jobs ≤ 3*repairFee C k N * jobs + 2000*C*r*(w+4)*price := by
  rw [Work.rate,add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right jobs ?_) ?_
  · unfold repairFee
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) b

theorem cost_win {prep ansTime packetTime paintingTime wrapTime valueTime resumeTime
    jobs past price grant z : ℕ}
    (a : t ≤ costRate k d.capacity * (past+1))
    (b : prep ≤ 600*d.capacity + 300)
    (u : past+1 ≤ price) (j : jobs+1 ≤ price)
    (m₀ : m ≤ Work.rate C k d.capacity r h * jobs + rebuildNil)
    (p₀ : h ≤ w)
    (l : n ≤ recoveryRate k d.capacity*(1+jobs))
    (p : valueTime ≤ paintingTime+resumeTime+wrapTime+2000*(d.capacity+1))
    (e : packetTime+paintingTime+wrapTime ≤ grant)
    (q : z ≤ 50*d.capacity+200) :
    shiftCost t prep ansTime (winCost z n packetTime m valueTime) ≤
      (ansTime+resumeTime+1000*d.capacity) + billRate C k d.capacity r w * price + grant := by
  have v := Nat.mul_le_mul_left 3 (price_split (C:=C) (k:=k) (N:=d.capacity)
    (by omega : 0 < price) u j)
  have i := replay_rate (C:=C) (k:=k) (N:=d.capacity) (r:=r) p₀
    (show jobs ≤ price by omega)
  have x : rebuildNil ≤ 100 := by decide
  rw [Nat.add_comm 1] at l
  rw [Nat.mul_assoc 3 (repairFee ..)] at i
  rw [billRate,add_mul,Nat.mul_assoc 3 (volumePrice ..)]
  unfold shiftCost winCost
  scalar_charges

theorem cost_miss {prep ansTime cropTime trunc past price : ℕ}
    (a : t ≤ costRate k d.capacity * (past+1))
    (b : prep ≤ 600*d.capacity + 300)
    (u : past+1 ≤ price)
    (j : missTime cropTime ≤ trunc+600*d.capacity+300) (C r w : ℕ) :
    shiftCost t prep ansTime (missTime cropTime) ≤
      (ansTime+trunc+1000*d.capacity) + billRate C k d.capacity r w * price := by
  have v := price_split (C:=C) (k:=k) (N:=d.capacity) (j:=0)
    (by omega : 0 < price) u (by omega)
  rw [billRate,add_mul,Nat.mul_assoc 3 (volumePrice ..)]
  unfold shiftCost
  scalar_charges

end
end FastLDMI.Blocking.Tree.Tier.Wide
