import FastLDMI.Blocking.Pipe.Wide.Run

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
namespace Event
variable (cert : Hit axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀ r₁ P i j X items)
  (region : Region g A y.terms (zones y.stack.path) δ V)
include cert region

variable (v₁ : Turn A δ V (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
include v₁

variable {r : ℕ} {z₂ : Physical d.capacity K}
    (e₁ : Work.Refreshed δ axis θ g A y.scratch k p d.globalRank f.finish.date r C
      (chosenSet y r₁ P i j) pkt z₁ (demands P r₁.tag.path) rr B b z₂ m)
include e₁

theorem award_price :
    let g₀ := replaced θ bal report.value.cache s y.terms P r₁.tag.path pkt
    let g₁ := resume x bal y s f report.value r₁ P z₁ g₀.value
    let next := deliveredTo y r₁ P f g₁.value rr B b z₂
    let r := remake δ θ (Q ∪ chosenSet y r₁ P i j) next
    let v := awarded δ θ x bal y Q s f report.value r₁ P i j z₁ pkt rr B b z₂
    v.value = r.value ∧ v.cost ≤ g₀.cost+g₁.cost+r.cost+2000*(d.capacity+1) := by
  let h := chosenPacket y r₁ P i j
  have a := cert.context.visit.now
  have v := sync_price (P:=P) (s:=s) (z₁:=z₁) a.placed a.below a.le
  have t : mass h.idle ≤ d.capacity :=
    (mass_sublist (idle_sublist ..)).trans ((Nat.le_add_left ..).trans (a.placed.count.trans a.le))
  have l : mass rr ≤ d.capacity := (Nat.le_add_left ..).trans
    (e₁.placed.count.trans (date_bound cert region v₁ e₁))
  let H := resume x bal y s f report.value r₁ P z₁ (replaced θ bal report.value.cache s y.terms P r₁.tag.path pkt).value
  have w₀ := promote_time (m₀:=H.value) (T:=y.terms \ P) (B:=B) (b:=b) (z₀:=z₂)
    (n:=f.finish.date) t l
  obtain ⟨eq,cost⟩ := v
  change (synchronized d _ _ h.idle _ _).value = _ at eq
  change (synchronized d _ _ h.idle _ _).cost ≤ _ at cost
  have pc : chosenPacket y r₁ P i j = h := rfl
  have r : (movedScreen s z₁ y.terms P r₁.tag.path).unused =
    domain (y.terms \ P) (idle P r₁.tag.path) := rfl
  have e₀ : h.mask = chosenSet y r₁ P i j := rfl
  have o : (promote H.value (y.terms \ P) h rr B b z₂ f.finish.date).value.next =
      deliveredTo y r₁ P f H.value rr B b z₂ := by rw [promote_value];rfl
  unfold H resume replaced at w₀ o
  simp only [awarded,award,pc,eq,r,replaced,resume,o,e₀,joined_eq]
  exact ⟨trivial,by scalar_charges⟩

end Event

end
end FastLDMI.Blocking.Tree.Tier.Wide
