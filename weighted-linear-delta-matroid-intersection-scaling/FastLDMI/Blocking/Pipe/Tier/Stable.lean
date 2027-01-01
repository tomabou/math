import FastLDMI.Blocking.Pipe.Tier.Private

/-! A logical snapshot. The checkpoint matrix and earlier support do not enter the runtime state. -/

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
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

structure Stable (α : Source d K) (g : Index d → Index d) (δ : Latch (Index d))
    (π : Plan) (bal : Curve.Balanced d) (A : Sq K d.capacity) (Q : SetOf d)
    (y : Chest d K) (e : Label d) : Prop where
  start : Begin α g Q A y.terms (zones y.stack.path)
  epoch : During α g δ bal A y Q e
  short : Short e π

structure Settings (α : Source d K) (g : Index d → Index d) (δ : Latch (Index d))
    (π : Plan) (p : ℕ) (x : Curve.Schedule) (θ : MM.Kernels) (C : ℕ) : Prop where
  source : Sound α g δ p
  method : Method d x θ C π α.bound

theorem Stable.region (h : Stable α g δ π bal A Q y e) (m : Settings α g δ π p x θ C) :
    Region g A y.terms (zones y.stack.path) δ (univ \ Q) :=
  h.start.region m.source

def Mark (δ : Latch (Index d)) (e : Label d) (U : SetOf d) (w : ℕ) :=
  w = e.paid + (δ.fees U).card

theorem Stable.current (h : Stable α g δ π bal A Q y e) :
    ∃ B, Hold bal e.load e.first e.last y.cursor B A y.terms y.stack.path y.stack.table
      y.diagonal.cache := by
  obtain ⟨_,B,_,_,_,_,y⟩ := h.epoch.track
  exact ⟨B,y⟩

theorem Stable.noEpoch (r : Begin α g Q A y.terms (zones y.stack.path))
    (z : y.stack.table.Represents A) (a : y.stack.table.table.pending.length ≤ d.globalRank/2)
    (b : Wall.height y.diagonal.cache (d.localRank/2)) (bal : Curve.Balanced d)
    (δ : Latch (Index d)) (π : Plan) : Stable α g δ π bal A Q y (reset d y.cursor) := by
  refine ⟨r,⟨by simp [reset,Latch.fees],Q,A,r.block,r.step,
    Partial.identity r.step.after _,by simp [reset],Ledger.start bal _ _ _ z a b⟩,
    ⟨Nat.zero_le _,Nat.zero_le _⟩⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
