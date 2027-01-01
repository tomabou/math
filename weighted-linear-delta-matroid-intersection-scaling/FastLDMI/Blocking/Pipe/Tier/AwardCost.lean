import FastLDMI.Blocking.Pipe.Tier.Stage

/-! The post-success routine returns exactly the wrapped state, with every array pass charged. -/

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

variable {dt mt : ℕ} (due : Debited d π δ C p e A Q (chosenSet y r₁ P i j)
    f.finish.table z₁ w pkt dt)
include due

variable (e₁₀ : Work.Refreshed δ axis θ g A y.scratch k p d.globalRank f.finish.date d.globalRank C
      (chosenSet y r₁ P i j) pkt z₁ (demands P r₁.tag.path) rr B b z₂ m)
include e₁₀

variable (wall : Listed π C bal e w f.finish.date report.value.cache table s
      (domain (y.terms \ P) (idle P r₁.tag.path)) y.terms pkt mt)
include wall

omit wall in
theorem award_price :
    let g₀ := painting θ π bal y e s f report.value r₁ P w pkt
    let g₁ := resume x bal y s f report.value r₁ P z₁ g₀.value
    let next := deliveredTo y r₁ P f g₁.value rr B b z₂
    let r := wrap δ θ π x bal s (domain (y.terms \ P) (idle P r₁.tag.path))
      y.terms next e (chosenSet y r₁ P i j) w pkt.size
    let v := awarded δ θ π x bal y e s f report.value r₁ P i j w z₁ pkt rr B b z₂
    v.value = r.value ∧ v.cost ≤ g₀.cost+g₁.cost+r.cost+2000*(d.capacity+1) := by
  let h := chosenPacket y r₁ P i j
  have a := cert.context.visit.now
  have v := sync_price (P:=P) (s:=s) (z₁:=z₁) a.placed a.below a.le
  obtain ⟨eq₀,m₀⟩ := domainMask_spec a.placed a.below a.le
  have t : mass h.idle ≤ d.capacity :=
    (mass_sublist (idle_sublist ..)).trans ((Nat.le_add_left ..).trans (a.placed.count.trans a.le))
  have l : mass rr ≤ d.capacity := (Nat.le_add_left ..).trans
    (e₁₀.placed.count.trans (Event.date_bound cert (st.region env) due.turn e₁₀))
  let H := resume x bal y s f report.value r₁ P z₁ (painting θ π bal y e s f report.value r₁ P w pkt).value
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
  unfold H resume painting at w₀ o
  simp only [awarded,award,pc,eq₀,eq,r,painting,resume,o,e₀]
  exact ⟨trivial,by scalar_charges⟩

end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
