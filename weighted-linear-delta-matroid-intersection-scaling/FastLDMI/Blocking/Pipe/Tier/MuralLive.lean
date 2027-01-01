import FastLDMI.Blocking.Pipe.Tier.Ready

/-! A settled head and a private append both satisfy the activation contract. -/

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

theorem mural_ok :
    let T := domain y.terms r₁.tag.path
    let R := domain (y.terms \ P) (idle P r₁.tag.path)
    let m := mural θ π bal e w f.finish.date f.finish.table report.value.cache s T R y.terms pkt
    Listed π C bal e w f.finish.date report.value.cache m.value s R y.terms pkt m.cost := by
  obtain ⟨B,l⟩ := st.current
  have h := current cert l
  have a := cert.panel.stage.arrival
  have q := cert.panel
  have v := cert.context
  have t := v.visit.now
  by_cases b : π.limit ≤ w
  · have k := h.now.expose t (fun _ m => (v.stock _ m).stored) v.array.rep h.origin
    have i := a.depth q.stage.prior.ready q.funds.rates q.proof
    have y := Event.range cert (st.region env) due.turn
    exact mural_pay env.method i k (h.now.ages.trans h.now.last) t.cap h.filled
      (h.filled.trans (v.array.room.trans q.stage.prior.habitat.rank)) (subset cert) y.1 y.2 b
  have b₀ := Nat.lt_of_not_ge b
  exact mural_short env.method h.lanes st.short (due.defer b₀).2.1 b₀ _ _ _ _ _ _ _


end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
