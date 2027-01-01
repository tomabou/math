import FastLDMI.Blocking.Pipe.Wide.Campaign
import FastLDMI.Blocking.Pipe.Tree.Life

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

def totalPrice (edge : Slots) (C k w L : ℕ) (y : Chest edge.area K)
    (calls check work gain : ℕ) :=
  L + finalRate edge.area.capacity C + 500*C*(edge.area.capacity*edge.root*w) +
    check + work + costByCall edge.area.capacity*calls +
    edge.flowRate C k w*stockLife y calls + edge.successRate C w*gain

structure Drain (edge : Slots) (C k w L : ℕ) (y : Chest edge.area K)
    (c : Archive.Context edge.area K) (time gain : ℕ) : Prop where
  pays : ∃ j check work,
    edge.area.trail*j ≤ 2*(edge.area.capacity-y.cursor) + Tree.credit edge.area.trail y.stack.path +
      2*edge.area.trail*gain ∧
    time ≤ totalPrice edge C k w L y j check work gain ∧
    check*meterScale edge.area ≤
      refreshBudget edge.area (edge.pointerFee C w) (4*j) (edge.area.capacity-y.cursor) +
      Screen.total (edge.pointerFee C w) edge.area.successes y.diagonal.pages ∧
    work*edge.area.bulk ≤
      10^26*tariff edge.area (edge.columnFee C w)*allowanceFor c y j

theorem Drain.last (h : time+200 ≤ L+finalRate edge.area.capacity C +
    500*C*(edge.area.capacity*edge.root*w)) :
    Drain edge C k w L y c₀ (settleTime time) gain := by
  refine ⟨⟨0,0,0,?_,?_,?_,?_⟩⟩
  · simp
  · unfold settleTime poll totalPrice
    scalar_charges
  · simp
  · simp

theorem Drain.step
    (f : Flow edge.area.trail y y₁ m)
    (e : y₁.cursor ≤ edge.area.capacity)
    (h : Paid edge C k w y y₁ c₀ c₁ t m)
    (b : Drain edge C k w L y₁ c₁ time gain) :
    Drain edge C k w L y c₀
      (advanceTime t (11*edge.area.capacity+11) time (11*edge.area.capacity+11)) (gain+m) := by
  obtain ⟨diag,vol,i,z,r⟩ := h.total
  obtain ⟨c,u,v,a,s⟩ := i.charged
  obtain ⟨j,i,l,m₀,t₀,y₀,w₀⟩ := b.pays
  refine ⟨⟨j+1,c+i,u+l,f.count_calls e m₀,?_,?_,?_⟩⟩
  · have e₀ : advanceTime t (11*edge.area.capacity+11) time (11*edge.area.capacity+11) ≤
        t + time + costByCall edge.area.capacity := by
      unfold advanceTime poll costByCall
      scalar_charges
    rw [totalPrice,f.life e]
    unfold totalPrice at t₀
    simp only [mul_add,mul_one]
    omega
  · rw [add_mul,f.refresh e]
    omega
  rw [add_mul]
  refine (Nat.add_le_add s w₀).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (f.allow e z)

end
end FastLDMI.Blocking.Tree.Tier.Wide
