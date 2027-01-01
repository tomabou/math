import FastLDMI.Blocking.Pipe.Tier.Outlet

/-! Prepare the step on every affected group. The nominal height and the effective rank stay separate. -/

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

theorem range : 0 < pkt.size ∧ pkt.size ≤ d.capacity := by
  rw [v₁.size]
  exact ⟨card_pos.mpr (used cert region),by simpa using card_le_univ (δ.trim (chosenSet y r₁ P i j))⟩

theorem follow : (movedScreen s z₁ y.terms P r₁.tag.path).MayFollow
    (packet y s f) r₁ P (domain y.terms r₁.tag.path) :=
  ⟨v₁.array.room,fun _ => Change.status cert.context cert.picked (area cert region) v₁⟩

theorem association (R : SetOf d) :
    Interactions (sheetRaw s z₁) (y.terms \ P) (Patch.corrected A pkt)
      (Tree.retained R P r₁.tag.path) := by
  have c := cert.context
  have h := c.visit.now.reference (fun _ m => v₁.stored (c.stock _ m).stored) v₁.array.rep
  exact h.restrict sdiff_subset (retained_sub ..).subset

theorem queued :
    Queue g A y.scratch k p d.globalRank f.finish.date (chosenSet y r₁ P i j)
      pkt f.finish.table z₁ (demands P r₁.tag.path) := by
  have z := cert.context
  have h := cert.panel.stage.prior.habitat
  exact Carry.queue cert.picked (area cert region) v₁ h.alt z.stock
    (z.visit.now.placed.widen le_rfl z.visit.now.future)
    z.visit.now.cap h.height h.rank cert.room

theorem reconstruct : ∃ ll B₂ b₂ z₃ t,
    Work.Refreshed δ axis θ g A y.scratch k p d.globalRank f.finish.date d.globalRank C
      (chosenSet y r₁ P i j) pkt z₁ (demands P r₁.tag.path) ll B₂ b₂ z₃ t :=
  Work.rebuild (queued cert region v₁)
    (fun _ h => Carry.fits cert.picked (area cert region) v₁ h)
    axis cert.panel.funds.permit


end Event

end
end FastLDMI.Blocking.Tree.Tier
