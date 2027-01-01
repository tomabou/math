import FastLDMI.Blocking.Pipe.Tree.Campaign

/-! Three additive accounts for a search sequence. Buffered capital is the stored work used to pay for later flushes. -/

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

def cash (C : ℕ) (y : Chest d K) :=
  bank C y + Wall.capital C d.capacity d.globalRank y.diagonal.cache

def cacheValue (x : Curve.Schedule) (C : ℕ) (y : Chest d K) :=
  Screen.total (checkCost x C) d.successes y.diagonal.pages

def costByLabel (d : Curve.Sizes) (C : ℕ) := 20000*C*d.capacity*d.globalRank
def costByWin (d : Curve.Sizes) (C : ℕ) := 2000*C*(d.levels*supportCost d)
def costByCall (N : ℕ) := 500*(N+1)
def costBySlot (d : Curve.Sizes) (x : Curve.Schedule) (C : ℕ) :=
  50000000000000*Fuel.tariff d x C

theorem Charged.amortized {c₁ : Archive.Context d K}
    (c : Charged x C k y y₁ c₀ c₁ t m n) :
    ∃ check work vol,
      vol + c₁.frame.reserve ≤ c₀.frame.reserve + 5*(y₁.cursor-y.cursor) ∧
      t + cash C y₁ ≤ cash C y + check + work + volumePrice C k d.capacity * traffic y y₁ +
        costByWin d C * m + costByLabel d C * n ∧
      check*meterScale d + cacheValue x C y₁ ≤
        refreshBudget d (checkCost x C) 4 (y₁.cursor-y.cursor) + cacheValue x C y ∧
      work*d.bulk ≤ costBySlot d x C*(vol+d.trail) := by
  obtain ⟨diag,vol,labels,h,v,w,r⟩ := c.total
  obtain ⟨check,work,e,s,u⟩ := h.charged
  refine ⟨_,_,_,w,?_,s,u⟩
  have b := Nat.mul_le_mul_left (4400*C) (Nat.mul_le_mul_left (d.capacity*d.globalRank) v)
  unfold updates at r
  unfold cash costByWin costByLabel
  ring_nf at b e r ⊢
  omega

end
end FastLDMI.Blocking.Tree
