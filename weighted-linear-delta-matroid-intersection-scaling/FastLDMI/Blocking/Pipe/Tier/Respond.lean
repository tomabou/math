import FastLDMI.Blocking.Pipe.Tier.Missed

/-! The epoch branch is total and certified on every valid diagonal panel. -/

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

namespace Panel
variable (cert : Tree.Panel axis g A θ x k p quota C y c₀ f s t report pay₀)
    (env : Settings α g δ π p x θ C)
    (st : Stable α g δ π bal A Q y e)
include cert env st

theorem done :
    ∃ u n, Period δ π axis g θ x k quota bal ⟨y,e⟩ u n ∧
      Verified α g δ π A Q x C k p quota bal ⟨y,e⟩ c₀ u n := by
  have z := cert.stage
  rcases z.arrival.outcome z.prior.ready cert.funds.rates cert.proof with
    ⟨u,h,v⟩|⟨r,P,u,l,w,ts,us,e₀,n⟩
  · exact ⟨_,_,.run cert.plan.run cert.formed cert.search (.miss u),missed cert st h v⟩
  obtain ⟨i,j,X,items,k⟩ := cert.hit u l w e₀ n
  exact Hit.done k env st

end Panel
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
