import FastLDMI.Blocking.Pipe.Tier.Stable

/-! The uncommitted epoch and the paid prefix both survive the speculative portion preceding a successful query. -/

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

namespace Hit
variable (cert : Tree.Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items)
    (env : Settings α g δ π p x θ C)
    (st : Stable α g δ π bal A Q y e)
include cert env st

omit env st in
theorem current (h : Hold bal e.load e.first e.last y.cursor B A y.terms y.stack.path
    y.stack.table y.diagonal.cache) :
    Hold bal e.load e.first e.last f.finish.date B A y.terms r₁.tag.path f.finish.table
      report.value.cache :=
  Ledger.carry cert.panel h cert.context.visit.now.placed cert.context.visit.now.le
    (Rewind.token_elders cert.panel.plan.agenda cert.issued)

theorem debit_ok :
    let U := chosenSet y r₁ P i j
    let v := debit δ θ π x e f.finish.table U
    Debited d π δ C p e A Q U f.finish.table v.value.2.1 v.value.1 v.value.2.2 v.cost := by
  obtain ⟨B,l⟩ := st.current
  have h := current cert l
  have u := st.region env
  have z := h.space
  rw [rewind_size] at z
  exact debited env.method st.short (by omega)
    cert.context.array cert.context.clear.alt u.sound (Event.active cert u)
    (Event.used cert u) cert.picked.reg (Event.below cert u)
    (st.start.width env.source (Event.block cert u))

omit env st in
theorem subset : domain (y.terms \ P) (idle P r₁.tag.path) ⊆ domain y.terms r₁.tag.path := by
  apply union_subset_union sdiff_subset
  intro i h
  obtain ⟨X,m,v⟩ := label_iff.mp h
  exact label_iff.mpr ⟨X,(mem_idle.mp m).1,v⟩


end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
