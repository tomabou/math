import FastLDMI.Blocking.Pipe.Wide.Secured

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

namespace Event
variable (cert : Hit axis g A ω edge.tools bal k p quota edge.area.capacity c τ y c₀ f s t report pay₀ r₁ P i j X items)
  (env : Epoch.Sound α g δ p)
  (st : Located α g δ k p bal A Q y c₀)
include cert env st

variable (wallet : Budget edge θ C)
include wallet

set_option maxHeartbeats 1600000 in
theorem won_with (q : PacketOf A δ Q (chosenSet y r₁ P i j) p edge.area.globalRank
      f.finish.table (z₁,pkt))
    (e : (packetize (d:=edge.area) δ θ f.finish.table (chosenSet y r₁ P i j)).value =
      (z₁,pkt)) :
    ∃ u n, ShiftRun δ ω axis g θ edge.tools k quota bal y Q u n ∧
      Verified edge C α g δ A Q k p quota bal y c₀ u n := by
  have h := cert.context
  have v := h.visit.now
  obtain ⟨a,r,d₀⟩ := cert.picked.recovered h.stock v.placed v.le
  have k₀ := st.history.region env
  obtain ⟨rr,B,b,z₂,m,r₀⟩ := reconstruct cert k₀ q.valid wallet.outer
  obtain ⟨y₀,z₀⟩ := refreshed cert k₀ q.valid wallet.outer
  obtain ⟨c₁,o⟩ := record cert k₀ q.valid y₀ z₀ (q.valid.array.room.trans wallet.royalties.global.le)
  refine ⟨_,_,?_,secured cert env st q.valid r₀ wallet q.values o rfl d₀ z₀⟩
  refine .run cert.panel.plan.run cert.panel.formed cert.panel.search ?_
  exact @Branch.win K _ _ edge.area δ axis g θ edge.tools k bal y Q s f (packet y s f) report.value
    (Ticket.bid (packet y s f).raw r₁) P i j (chosenPacket y r₁ P i j)
    a z₁ pkt rr B b z₂ m cert.response cert.indices r e r₀.run

theorem win :
    ∃ u n, ShiftRun δ ω axis g θ edge.tools k quota bal y Q u n ∧
      Verified edge C α g δ A Q k p quota bal y c₀ u n :=
  won_with cert env st wallet (pack cert env st wallet.outer.square wallet.royalties.global) rfl

end Event

end
end FastLDMI.Blocking.Tree.Tier.Wide
