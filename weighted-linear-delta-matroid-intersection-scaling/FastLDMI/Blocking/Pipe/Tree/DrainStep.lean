import FastLDMI.Blocking.Pipe.Tree.Life

/-! Adding one program invocation debits each account exactly once. -/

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

theorem Drain.step
    (f : Flow d.trail y y₁ m) (w : y₁.cursor ≤ d.capacity)
    (h : Charged x C k y y₁ c₀ c₁ t m n)
    (b : Drain x C k L y₁ c₁ time gain count) :
    Drain x C k L y c₀ (advanceTime t time (11*d.capacity+11)) (gain+m) (n+count) := by
  obtain ⟨c,u,v,z,r,a,s⟩ := h.amortized
  obtain ⟨j,i,l,m₀,t₀,y₀,w₀⟩ := b.pays
  refine ⟨⟨j+1,c+i,u+l,f.count_calls w m₀,?_,?_,?_⟩⟩
  · have e : advanceTime t time (11*d.capacity+11) ≤ t + time + costByCall d.capacity := by
      unfold advanceTime poll costByCall
      scalar_charges
    rw [balance,f.life w]
    unfold balance at t₀
    simp only [mul_add,mul_one]
    omega
  · rw [add_mul,f.refresh w]
    omega
  rw [add_mul]
  refine (Nat.add_le_add s w₀).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (f.allow w z)

end
end FastLDMI.Blocking.Tree
