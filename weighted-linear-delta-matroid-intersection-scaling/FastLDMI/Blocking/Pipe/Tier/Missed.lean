import FastLDMI.Blocking.Pipe.Tier.Compact

/-! A failed panel retains the frozen prefix and its ledger. -/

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

omit env in
theorem missed (h : pay₀.winner = none) (v : Rejected (packet y s f) f.claims) :
    Verified α g δ π A Q x C k p quota bal ⟨y,e⟩ c₀
      (failed e (crop y f report.value).value)
      (shiftCost t (prepare y f).cost report.cost (missCost (crop y f report.value).cost)) := by
  have a := cert.stage
  have b := a.prior.ready
  have d₀ := cert.funds.rates
  have w := a.arrival
  have r := a.fence (a.agenda.last a.view)
  obtain ⟨m,z⟩ := w.truncated b d₀ cert.proof r h
  have p := w.rejection_charge b d₀ cert.proof (domain y.terms f.finish.path)
  have q := a.agenda.rejected a.view w.paths v
  simp only [cert.empty_value,failed,union_empty]
  refine ⟨cert.failed_flow _,A,_,⟨a.agenda.finish,a.destination,m,rfl,rfl⟩,
    (by simpa only [union_empty] using compacted cert st v),q.push,⟨?_⟩⟩
  rw [a.length] at p
  refine ⟨_,_,miss_charge p (w.vault b d₀ cert.proof),cert.tallied z,?_⟩
  have z₀ := Ledger.wealth cert e.load
  have v₀ := miss_cost (ansTime:=report.cost) cert.covered cert.overhead
    (show (f.finish.date-y.cursor)+1 ≤
      (f.finish.date-y.cursor)+(reserve y.stack.path-reserve f.finish.path)+1 by omega)
    cert.empty_cost rfl a.cursor e (lengthCharge π α.bound) C (labels:=(δ.fees ∅).card)
  simp only [cash,Ledger.cost,traffic,card_empty,show (packet y s f).sources = y.terms from rfl,
    show (truncate report.value y.terms (domain y.terms f.finish.path)).value.cache =
      report.value.cache from rfl]
  unfold Ledger.cost at z₀
  rw [z₀]
  omega

end Panel
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
