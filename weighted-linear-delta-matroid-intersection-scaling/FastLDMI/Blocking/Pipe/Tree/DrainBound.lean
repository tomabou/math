import FastLDMI.Blocking.Pipe.Tree.DrainBounds

/-! The charged campaign scales with the rounded layer count and the number of physical labels returned. -/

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

def campaignFee (d : Curve.Sizes) (x : Curve.Schedule) (C k : ℕ) :=
  finalRate d.capacity C + refreshPay d x C 20 2 + searchFee d x C +
  costByCall d.capacity * (5*d.capacity) + volumePrice C k d.capacity * (7*d.capacity) +
  2000*C * (d.capacity * d.capacity * d.localRank)

structure EmptyCredit (C : ℕ) (y : Chest d K) (c : Archive.Context d K) : Prop where
  cashless : cash C y = 0
  blank : y.diagonal.pages = Archive.blank d
  old : c.frame.reserve = 0

theorem Drain.bound (a : Budget d x θ C) (z : EmptyCredit C y c₀)
    (g : gain ≤ d.successes) (w : space y ≤ d.capacity)
    (b : Drain x C k L y c₀ time gain count) :
    time ≤ L + campaignFee d x C k + costByLabel d C * count := by
  obtain ⟨calls,c,u,h,v,e,q⟩ := b.pays
  obtain ⟨l,r,m⟩ := periods_bound a.rates.shape h g
  have b₀ := work_bound a.rates z.old l q
  have b₁ := check_bound a.rates z.blank r e
  have b₂ := Nat.mul_le_mul_left (costByCall d.capacity) m
  have p : stockLife y calls ≤ 7*d.capacity := by unfold stockLife;unfold space at w;omega
  have b₃ := Nat.mul_le_mul_left (volumePrice C k d.capacity) p
  have b₄ : costByWin d C * gain ≤ 2000*C*(d.capacity*d.capacity*d.localRank) := by
    rw [costByWin,mul_assoc (2000*C)]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ g).trans a.allowance.total)
  rw [balance,z.cashless] at v
  unfold campaignFee
  omega

end
end FastLDMI.Blocking.Tree
