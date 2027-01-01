import FastLDMI.Blocking.Pipe.Tier.Certify

/-! Composition of clipped reconstruction, the activated pages, and all pending epoch charges. -/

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

set_option maxHeartbeats 1800000 in
theorem verified
    (q : painting θ π bal y e s f report.value r₁ P w pkt = Result.mk table mt)
    (h : a ≤ recoveryRate k d.capacity * (1+jobSize (demands P r₁.tag.path)))
    (receipt : Statement x C bal y c₀ f s report r₁ P z₁
      (resume x bal y s f report.value r₁ P z₁ table) c₁) :
    let v := awarded δ θ π x bal y e s f report.value r₁ P i j w z₁ pkt rr B b z₂
    let z := winCost (corners y.terms P r₁.left).cost a dt m v.cost
    Verified α g δ π A Q x C k p quota bal ⟨y,e⟩ c₀ ⟨v.value,chosenSet y r₁ P i j,1⟩
      (shiftCost t (prepare y f).cost report.cost z) := by
  have h₀ := st.region env
  let j := resume x bal y s f report.value r₁ P z₁ table
  have i₀ := Event.next cert h₀ due.turn e₁₀ receipt
  have r₀ := stationed cert env st due e₁₀ j.value receipt.pivot
  obtain ⟨r,o⟩ := finish cert env st due e₁₀ wall j.value rfl i₀ r₀
  have x₀ := paid cert env st due e₁₀ wall j.value rfl o
  have u := award_price cert env st due e₁₀
  simp only [q] at u
  obtain ⟨aa,tt⟩ := u
  simp only [aa]
  obtain ⟨vol,y₀,l⟩ := receipt.cost
  refine paid_transfer r (Event.success_flow cert h₀ due.turn e₁₀ j.value)
    (Event.advancing cert h₀ due.turn e₁₀ receipt) y₀ l ?_
  have rp := repair_cost (k:=k) env.method.budget due.actual
    (show jobSize (demands P r₁.tag.path) ≤ d.capacity from (Nat.le_add_left ..).trans cert.room)
  refine run_cost cert.panel.covered cert.panel.overhead ?_ ?_ (Nat.le_add_right ..)
    e₁₀.time rp h tt x₀ (corners_time cert.picked.best.2.1.1 r₁.left)
  · simp only [traffic,deliveredTo];omega
  have w := Event.stock_bound cert h₀ due.turn e₁₀ j.value.active
  change _ ≤ traffic y (deliveredTo y r₁ P f j.value rr B b z₂)
  simp only [traffic,deliveredTo]
  omega

end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
