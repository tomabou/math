import FastLDMI.Blocking.Pipe.Tier.Flow

/-! Both the next search certificate and the extension guarantee follow from the same update. -/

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

namespace Event
variable (cert : Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items)
  (region : Region g A y.terms (zones y.stack.path) δ V)
include cert region

variable (v₁ : Turn A δ V (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
include v₁

variable {z₂ : Physical d.capacity K}
    (e₁ : Work.Refreshed δ axis θ g A y.scratch k p d.globalRank f.finish.date d.globalRank C
      (chosenSet y r₁ P i j) pkt z₁ (demands P r₁.tag.path) rr B b z₂ m)
include e₁

variable (receipt : Statement x C cert.panel.funds.rates.shape y c₀ f s report r₁ P z₁
    (resume x cert.panel.funds.rates.shape y s f report.value r₁ P z₁ table) c₁)
include receipt

theorem next :
    Present g (Patch.corrected A pkt) k p cert.panel.funds.rates.shape
      (deliveredTo y r₁ P f (resume x cert.panel.funds.rates.shape y s f report.value r₁ P z₁ table).value rr B b z₂) c₁ := by
  have z := cert.context
  have h := cert.panel.stage.prior.habitat
  have w := z.visit.now
  let J := resume x cert.panel.funds.rates.shape y s f report.value r₁ P z₁ table
  obtain ⟨E,d,act⟩ := receipt.pivot
  refine ⟨Carry.restored cert.picked (area cert region) v₁ z d act e₁ (date_bound cert region v₁ e₁) h.height h.rank,?_,
    receipt.ready,receipt.source,receipt.future⟩
  have v := (w.placed.widen le_rfl w.future).sublist (retained_sub J.value.active P r₁.tag.path)
  exact ⟨⟨_,_,rfl,v,e₁.placed,receipt.allowed,by
    rw [receipt.raw]
    exact association cert region v₁ _⟩⟩

theorem advancing :
    let y₁ := deliveredTo y r₁ P f (resume x cert.panel.funds.rates.shape y s f report.value r₁ P z₁ table).value rr B b z₂
    Push g A y.terms (zones y.stack.path) (Patch.corrected A pkt)
      y₁.terms (zones y₁.stack.path) (chosenSet y r₁ P i j) 1 := by
  obtain ⟨E,d,act⟩ := receipt.pivot
  have v := cert.context.visit.now
  have w := Carry.rejoin cert.picked (area cert region) v₁ cert.context.outside d act v.placed v.le e₁.phases
  exact Carry.push cert.picked (area cert region) v₁ cert.context.outside cert.first w.support



end Event

end
end FastLDMI.Blocking.Tree.Tier
