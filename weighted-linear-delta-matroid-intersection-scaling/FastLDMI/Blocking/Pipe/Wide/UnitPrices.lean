import FastLDMI.Blocking.Pipe.Wide.Accounts
import FastLDMI.Blocking.Pipe.Tree.DrainBounds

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
  {N m n k b c t h q z ℓ C G L M a : ℕ} {ω : BandInput.Swift.Reader} {τ w : ℕ} {edge : Slots}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index edge.area → Index edge.area} {A B : Sq K edge.area.capacity}
    {S T P H R U : SetOf edge.area} {s : Sheet edge.area.capacity} {f : Forecast edge.area.capacity K}
    {bal : Curve.Balanced edge.area} {c₀ : Archive.Context edge.area K} {m₀ : Archive.State edge.area K}
    {axis : Axis (Index edge.area)} {z₀ z₁ : Physical edge.area.capacity K} {ll rr : List (Group edge.area.capacity K)}
    {r₁ : Authority edge.area.capacity K} {u v i j : Index edge.area}

variable {y y₁ : Chest edge.area K} {z : PacketInput edge.area K} {D₀ : Table edge.area.capacity K}
    {F₀ : SetOf edge.area} {X : Group edge.area.capacity K} {items : List (Record edge.area.capacity K)}

variable {ans : Answer edge.area K} {report : Result (Answer edge.area K)} {move move₁ : Movement edge.area K}
    {parcel : Extract edge.area.capacity K} {m₁ : Archive.State edge.area K} {pkt : Physical.Packet K edge.area.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index edge.area)} {V : SetOf edge.area} {table table₀ : Local edge.area K} {c₁ : Archive.Context edge.area K}
variable {α : Epoch.Source edge.area K} {Q Q₁ Q₂ : SetOf edge.area} {r : ℕ} {z₂ : Physical edge.area.capacity K}
  {B₁ B₂ : Sq K edge.area.capacity} {D₁ D₂ : Movement edge.area K}
variable {gain fee count calls time check work vol : ℕ}

def campaignFee (edge : Slots) (C k w : ℕ) :=
  finalRate edge.area.capacity C + costByCall edge.area.capacity*(5*edge.area.capacity) +
    3*volumePrice C k edge.area.capacity*(7*edge.area.capacity) +
    10^28*searches edge.area.capacity*edge.fund C w

theorem corrections (a : edge.Licensed C) (bal : Curve.Balanced edge.area)
    (g : gain ≤ edge.area.successes) (w : ℕ) :
    500*C*(edge.area.capacity*edge.root*w) +
      2000*C*edge.root*(w+4)*(7*edge.area.capacity) + edge.successRate C w*gain ≤
        500*edge.fund C w := by
  have e := a.toCapacity
  have h := (Nat.le_mul_of_pos_right edge.root (Slots.root_pos e (positive_capacity bal))).trans
    (e.depth.le.trans (Nat.le_mul_of_pos_right _ (Slots.speed_pos e bal)))
  have i := Nat.mul_le_mul_left (C*edge.area.capacity) h
  have j := (Nat.mul_le_mul_left _ g).trans (Slots.allowance e bal C w)
  unfold Slots.successRate Slots.fund
  ring_nf at j i ⊢
  omega

theorem Drain.bound (a : edge.Licensed C) (bal : Curve.Balanced edge.area)
    (blank : y.diagonal.pages = Archive.blank edge.area)
    (old : c₀.frame.reserve = 0)
    (g : gain ≤ edge.area.successes) (v : space y ≤ edge.area.capacity)
    (b : Drain edge C k w L y c₀ time gain) :
    time ≤ L + campaignFee edge C k w := by
  obtain ⟨calls,c,u,h,i,e,q⟩ := b.pays
  obtain ⟨l,r,m⟩ := periods_bound bal h g
  have b₀ := column_account a bal old l q
  have b₁ := (check_bound (covers a bal w) blank r e).trans (pointer_account a bal w)
  have b₂ := Nat.mul_le_mul_left (costByCall edge.area.capacity) m
  have p : stockLife y calls ≤ 7*edge.area.capacity := by
    unfold stockLife;unfold space at v;omega
  have b₃ := Nat.mul_le_mul_left (edge.flowRate C k w) p
  have b₄ := (corrections a bal g w).trans (Nat.mul_le_mul_left 500
    (Nat.le_mul_of_pos_left _ (Fuel.search_pos edge.area.capacity)))
  rw [totalPrice] at i
  unfold Slots.flowRate billRate at b₃ i
  conv_rhs at b₃ => rw [add_mul]
  unfold campaignFee
  rw [mul_assoc (10^28)]
  rw [mul_assoc (10^27)] at b₀
  rw [mul_assoc 300000000] at b₁
  omega

end
end FastLDMI.Blocking.Tree.Tier.Wide
