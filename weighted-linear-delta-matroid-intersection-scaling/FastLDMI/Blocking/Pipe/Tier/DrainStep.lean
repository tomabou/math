import FastLDMI.Blocking.Pipe.Tier.Drain

/-! The active volume and the scalar replay costs telescope together with the epoch potential. -/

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

theorem Drain.step
    (f : Flow d.trail Y.node Z.node m) (w : Z.node.cursor ≤ d.capacity)
    (h₀ : Invoiced x C k M Y Z c₀ c₁ t m n h)
    (u : Drain x C k L M Z c₁ time gain fee count) :
    Drain x C k L M Y c₀ (advanceTime t time (11*d.capacity+11))
      (gain+m) (n+fee) (h+count) := by
  obtain ⟨i,v,r,z,r₀⟩ := h₀.total
  obtain ⟨c,b,d₀,a,s⟩ := r.charged
  obtain ⟨j,k₀,l,m₀,t₀,y₀,w₀⟩ := u.pays
  refine ⟨⟨j+1,c+k₀,b+l,f.count_calls w m₀,?_,?_,?_⟩⟩
  · have e : advanceTime t time (11*d.capacity+11) ≤ t + time + costByCall d.capacity := by
      unfold advanceTime poll costByCall
      scalar_charges
    have p := f.monotone
    rw [bill,f.life w,show d.capacity-Y.node.cursor =
      (Z.node.cursor-Y.node.cursor)+(d.capacity-Z.node.cursor) by omega,split_tax]
    unfold bill at t₀
    rw [Nat.mul_add _ j,Nat.mul_one,Nat.mul_add _ (traffic ..)]
    omega
  · rw [add_mul,f.refresh w]
    unfold cacheValue at *
    omega
  rw [add_mul]
  refine (Nat.add_le_add s w₀).trans ?_
  unfold costBySlot
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (f.allow w z)

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
