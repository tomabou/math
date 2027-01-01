import FastLDMI.Blocking.Pipe.Wide.Miss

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
  {N m n k b c t h q z ℓ C G L M a : ℕ} {ω : BandInput.Swift.Reader} {τ w : ℕ} {edge : Slots}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index edge.area → Index edge.area} {A B : Sq K edge.area.capacity}
    {S T P H R U : SetOf edge.area} {s : Sheet edge.area.capacity} {f : Forecast edge.area.capacity K}
    {bal : Curve.Balanced edge.area} {c₀ : Archive.Context edge.area K} {m₀ : Archive.State edge.area K}
    {axis : Axis (Index edge.area)} {z₀ z₁ : Physical edge.area.capacity K} {ll rr : List (Group edge.area.capacity K)}
    {r₁ : Authority edge.area.capacity K} {u v i j : Index edge.area}

variable {y y₁ : Chest edge.area K} {z : PacketInput edge.area K} {D₀ : Table edge.area.capacity K}
    {F₀ : SetOf edge.area} {X : Group edge.area.capacity K} {items : List (Record edge.area.capacity K)}

variable {ans : Answer edge.area K} {report : Result (Answer edge.area K)} {move move₁ : Movement edge.area K}
    {parcel : Extract edge.area.capacity K} {m₁ : Archive.State edge.area K} {pkt : Physical.Packet K edge.area.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index edge.area)} {V : SetOf edge.area} {table table₀ : Local edge.area K} {c₁ : Archive.Context edge.area K}
variable {α : Epoch.Source edge.area K} {Q Q₁ Q₂ : SetOf edge.area} {r : ℕ} {z₂ : Physical edge.area.capacity K}
  {B₁ B₂ : Sq K edge.area.capacity} {D₁ D₂ : Movement edge.area K}

/-- Totality, progress and the amortized certificate for a single segment.
The initial width supplied to the proof is capacity. All charges are proved
again at the actual width of the prefix in the postcondition. -/
theorem segment (axis : Axis (Index edge.area))
    (sw : BandInput.Swift.Available ω)
    (env : Epoch.Sound α g δ p) (wallet : Budget edge θ C)
    (st : Located α g δ k p bal A Q y c₀)
    (remaining : y.stack.path ≠ []) (room : space y + 2*quota ≤ edge.area.capacity) :
    ∃ u n, ShiftRun δ ω axis g θ edge.tools k quota bal y Q u n ∧
      Verified edge C α g δ A Q k p quota bal y c₀ u n := by
  have a := wallet.royalties
  have r : space y ≤ edge.area.capacity := (Nat.le_add_right ..).trans room
  obtain ⟨f,t,q⟩ := project axis quota 0 st.now.habitat r
  obtain ⟨s₀,v,e,l⟩ := st.now.prepare q.agenda
  obtain ⟨report,y₀,out,d₀⟩ := start sw v.arrival st.now.ready
    (covers a bal edge.area.capacity) (credit a bal edge.area.capacity)
    (q.agenda.finish.array.room.trans a.global.le) st.memory.diagonal
  have m : Panel axis g A ω edge.tools bal k p quota edge.area.capacity
      (edge.columnFee C edge.area.capacity) (edge.pointerFee C edge.area.capacity)
      y c₀ f s₀ t report out :=
    ⟨v,q,e,l,y₀,d₀,remaining,room⟩
  exact m.done env st wallet

end
end FastLDMI.Blocking.Tree.Tier.Wide
