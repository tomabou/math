import FastLDMI.Blocking.Pipe.Tier.Invoiced

/-! The only changes after an epoch renewal affect inactive entries of the physical presentation. -/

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

theorem paid_transfer (r : Recorded α g δ π bal k p y₁ B c₁ (Q ∪ U) Z)
    (ma : Flow quota y y₁ 1)
    (e₀ : Push g A y.terms (zones y.stack.path) B y₁.terms (zones y₁.stack.path) U 1)
    {diag vol : ℕ}
    (i : Combine.Invoice x C y.diagonal y₁.diagonal diag (y₁.cursor-y.cursor) vol)
    (z : vol+c₁.frame.reserve ≤ c₀.frame.reserve+5*(y₁.cursor-y.cursor))
    (o : t+cash C Z ≤ diag + cash C ⟨y,e⟩ +
      3*volumePrice C k d.capacity*traffic y y₁ +
      tax d C (lengthCharge π α.bound) 1 (δ.fees U).card U.card (y₁.cursor-y.cursor)) :
    Verified α g δ π A Q x C k p quota bal ⟨y,e⟩ c₀ ⟨Z,U,1⟩ t := by
  obtain ⟨u,tb,s⟩ := r.alike
  obtain ⟨H,q,l,v⟩ := r.result
  refine ⟨?_,H,c₁,l,v,?_,⟨diag,vol,?_,?_,?_⟩⟩
  · simp only [s]
    exact ⟨ma.small,ma.monotone,ma.progress,ma.slots,ma.money⟩
  · simp only [s]
    intro m X Y g r
    exact e₀ m X Y g (response_transfer q.symm r)
  · obtain ⟨j,m,l,o,p⟩ := i.charged
    simp only [s]
    exact ⟨⟨j,m,l,o,p⟩⟩
  · simp only [s]
    exact z
  simp only [s]
  exact o

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
