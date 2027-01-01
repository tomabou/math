import FastLDMI.Blocking.Pipe.Tier.Price

/-! On closing the epoch we pay for its entire uncommitted rank and the first diagonal corrections. -/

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

theorem charged_pay (M : Archive.State d K) (mk : M.cache = table) (v : π.limit ≤ w) :
    let y₁ := deliveredTo y r₁ P f M rr B b z₂
    dt+mt+Ledger.cost C 0 y₁ ≤ Ledger.cost C e.load y +
      immediate d C e.load pkt.size (f.finish.date-e.first) := by
  obtain ⟨i₀,j₀⟩ := st.current
  have z := frozen_price (current cert j₀).filled C
  have u := (due.pay v).2
  have l := (wall.pay v).2
  have a := immediate_price env.method.budget (h:=e.load)
    (by have := st.short.amount;have := env.method.room;omega) pkt.size (f.finish.date-e.first)
  rw [←Ledger.wealth cert.panel e.load]
  simp only [deliveredTo,Ledger.cost,Ledger.spent,rewind_zero,mk,potential_eq e₁₀.extend]
  rw [show Front.bottom table 0 = table by simp [Front.bottom]]
  omega

end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
