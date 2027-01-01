import FastLDMI.Blocking.Pipe.Wide.Launch
import FastLDMI.Blocking.Pipe.Tier.Confirm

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
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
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
namespace Hit
variable (cert : Hit axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀ r₁ P i j X items)
include cert

theorem range : Below p (chosenSet y r₁ P i j) := by
  have e := cert.panel.stage
  have c := cert.context
  exact cert.picked.inside c.visit.now.below (e.prior.habitat.below.mono cert.first.sub)

theorem spare :
    f.finish.date + reserve r₁.tag.path ≤ space y + 2*quota := by
  have a := cert.panel.plan.pace.limit _ cert.issued
  have b := cert.commit.amount
  unfold space
  omega

theorem room :
    f.finish.date + jobSize (demands P r₁.tag.path) ≤ d.capacity := by
  have d := cert.spare.trans cert.panel.room
  have t := split_reserve P r₁.tag.path
  have v := jobs_cost (demands P r₁.tag.path)
  omega

end Hit

namespace Event
variable (cert : Hit axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀ r₁ P i j X items)
  (region : Region g A y.terms (zones y.stack.path) δ V)
include cert region

theorem area : Region g A y.terms (zones (r₁.tag.path++[X])) δ V := region.sub cert.first.sub

theorem active : chosenSet y r₁ P i j ⊆ V :=
  (area cert region).live cert.picked

theorem touched : i ∈ δ.trim (chosenSet y r₁ P i j) :=
  region.term cert.picked.source₁ (mem_union_left _ (mem_insert_self _ _))

theorem used : (δ.trim (chosenSet y r₁ P i j)).Nonempty := ⟨_,touched cert region⟩

theorem trimmed : Reg A (δ.trim (chosenSet y r₁ P i j)) :=
  (region.sound.trim_ok cert.context.clear.alt (active cert region)).mpr cert.picked.reg

theorem below : Below p (δ.trim (chosenSet y r₁ P i j)) := cert.range.mono δ.trim_sub

theorem block : Block g A y.terms (zones y.stack.path) (chosenSet y r₁ P i j) :=
  ⟨cert.picked.reg,_,insert_subset cert.picked.source₁ (singleton_subset_iff.mpr cert.picked.source₂),
    _,cert.picked.result.1.1.trans cert.first.sub,cert.picked.result.1.2.1,rfl⟩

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

theorem reconstruct {r : ℕ} (a : Permit θ d.capacity r C) : ∃ ll B₂ b₂ z₃ t,
    Work.Refreshed δ axis θ g A y.scratch k p d.globalRank f.finish.date r C
      (chosenSet y r₁ P i j) pkt z₁ (demands P r₁.tag.path) ll B₂ b₂ z₃ t :=
  Work.rebuild (queued cert region v₁)
    (fun _ h => Carry.fits cert.picked (area cert region) v₁ h)
    axis a

end Event

end
end FastLDMI.Blocking.Tree.Tier.Wide
