import FastLDMI.Blocking.Pipe.Wide.Width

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
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} 
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}

structure Located (α : Epoch.Source d K) (g : Index d → Index d) (δ : Latch (Index d))
    (k p : ℕ) (bal : Curve.Balanced d) (A : Sq K d.capacity) (Q : SetOf d)
    (y : Chest d K) (c : Archive.Context d K) : Prop where
  history : Epoch.Begin α g Q A y.terms (zones y.stack.path)
  memory : Memory α δ Q y
  now : Present g A k p bal y c

namespace Event
variable (cert : Hit axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀ r₁ P i j X items)
  (env : Epoch.Sound α g δ p)
  (st : Located α g δ k p bal A Q y c₀)
include cert env st

variable (v₁ : Turn A δ (univ \ Q) (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
include v₁

variable {r : ℕ} {z₂ : Physical d.capacity K}
    (e₁ : Work.Refreshed δ axis θ g A y.scratch k p d.globalRank f.finish.date r C
      (chosenSet y r₁ P i j) pkt z₁ (demands P r₁.tag.path) rr B b z₂ m)
include e₁

theorem stationed (u : Archive.State d K)
    (r : ∃ E, Route.Dual (packet y s f).raw y.terms P
      ((packet y s f).raw r₁.left) ((packet y s f).raw r₁.right) E ∧
      u.active = livePart (packet y s f).raw E y.terms P r₁.tag.path) :
    let y₁ := deliveredTo y r₁ P f u rr B b z₂
    Epoch.Begin α g (Q ∪ chosenSet y r₁ P i j) (Patch.corrected A pkt)
      y₁.terms (zones y₁.stack.path) := by
  have v := cert.context.visit.now
  have x := st.history.region env
  have m₀ := Event.area cert x
  obtain ⟨E,d₀,h⟩ := r
  have m := Carry.rejoin cert.picked m₀ v₁ cert.context.outside d₀ h v.placed v.le e₁.phases
  have w := m.support.sub
  have k := Carry.residue cert.picked m₀ v₁ cert.context.outside
  exact st.history.reach (Event.block cert x) v₁.step sdiff_subset
    (w.trans (sdiff_subset.trans cert.first.sub)) ((union_subset_union Subset.rfl w).trans k)

omit env in
theorem back (u : z₁ = f.finish.table.extend pkt.update) :
    (underlying z₂).Represents α.matrix := by
  rw [← restore_all,e₁.extend.depth]
  apply Rewind.jobs e₁.run e₁.stock
  rw [restore_all]
  exact drawn v₁.valid u (projected st.memory.origin st.now cert.panel.plan cert.panel.room)

end Event

end
end FastLDMI.Blocking.Tree.Tier.Wide
