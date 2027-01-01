import FastLDMI.Blocking.Pipe.Wide.Verified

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

variable (v₁ : Turn A δ (univ \ Q) (chosenSet y r₁ P i j) p edge.area.globalRank f.finish.table z₁ pkt)
include v₁

variable (e₁ : Work.Refreshed δ axis θ g A y.scratch k p edge.area.globalRank f.finish.date edge.root C
      (chosenSet y r₁ P i j) pkt z₁ (demands P r₁.tag.path) rr B b z₂ m)
include e₁
variable (wallet : Budget edge θ C)
  (append : z₁ = f.finish.table.extend pkt.update)
include wallet append

omit e₁ in
theorem update_cost (Y : Chest edge.area K) (j₀ : width α δ (Q ∪ chosenSet y r₁ P i j) ≤ w) :
    (packetize (d:=edge.area) δ θ f.finish.table (chosenSet y r₁ P i j)).cost +
      (replaced θ bal report.value.cache s y.terms P r₁.tag.path pkt).cost +
      (remake δ θ (Q ∪ chosenSet y r₁ P i j) Y).cost ≤ edge.successRate C w := by
  have u₀ := st.history.region env
  obtain ⟨p₀,m⟩ := range cert u₀ v₁
  obtain ⟨t,_,js⟩ := sizes cert env st v₁ append
  have a := t.trans j₀
  have b := js.trans j₀
  have e := wallet.royalties.toCapacity
  have q := Slots.work_le e bal C w
  have h : max f.finish.table.table.pending.length (δ.trim (chosenSet y r₁ P i j)).card ≤ w := by
    rw [← v₁.size]
    omega
  have v := packetize_cost (d:=edge.area) wallet.quick f.finish.table (used cert u₀)
    (cert.context.array.room.trans e.global.le)
  have r := remake_cost wallet.quick (new_used cert env st) Y
  rw [Nat.mul_assoc 3500] at v r
  have v' := v.trans (Nat.mul_le_mul_left 3500 ((Nat.mul_le_mul_left C
    (Nat.mul_le_mul_left _ h)).trans q))
  have r' := r.trans (Nat.mul_le_mul_left 3500 ((Nat.mul_le_mul_left C
    (Nat.mul_le_mul_left _ b)).trans q))
  have a₀ := (Diagonal.update wallet bal p₀ m cert.panel.proof.zero (standard bal)
    s (domain (y.terms \ P) (idle P r₁.tag.path)) y.terms).trans
    (Nat.mul_le_mul_left _ (Slots.grantOne_mono (by omega : pkt.size ≤ w) edge C))
  unfold Slots.successRate replaced
  omega

end Event

end
end FastLDMI.Blocking.Tree.Tier.Wide
