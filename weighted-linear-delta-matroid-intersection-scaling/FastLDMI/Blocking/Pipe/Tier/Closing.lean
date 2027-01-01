import FastLDMI.Blocking.Pipe.Tier.Grouping

/-! Whether or not the epoch closes, the newly delivered stack remains valid. -/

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

theorem finish (M : Archive.State d K) (mk : M.cache = table)
    (n : Present g (Patch.corrected A pkt) k p bal (deliveredTo y r₁ P f M rr B b z₂) c₁)
    (base : Begin α g (Q ∪ chosenSet y r₁ P i j) (Patch.corrected A pkt)
      (deliveredTo y r₁ P f M rr B b z₂).terms (zones (deliveredTo y r₁ P f M rr B b z₂).stack.path)) :
    let y₁ := deliveredTo y r₁ P f M rr B b z₂
    let r := wrap δ θ π x bal s (domain (y.terms \ P) (idle P r₁.tag.path))
      y.terms y₁ e (chosenSet y r₁ P i j) w pkt.size
    Recorded α g δ π bal k p y₁ (Patch.corrected A pkt) c₁
      (Q ∪ chosenSet y r₁ P i j) r.value ∧
    Case π C y₁ e (chosenSet y r₁ P i j) w pkt.size r.value r.cost := by
  let y₁ := deliveredTo y r₁ P f M rr B b z₂
  have hh := n.habitat
  by_cases d₀ : π.limit ≤ w
  · obtain ⟨r,t⟩ := close_case d₀ y₁ e (chosenSet y r₁ P i j) pkt.size θ δ x bal s
      (domain (y.terms \ P) (idle P r₁.tag.path)) y.terms
    have z : z₂.table.pending.length ≤ d.globalRank/2 :=
      e₁₀.extend.depth.le.trans (due.pay d₀).1
    have d : Wall.height M.cache (d.localRank/2) := mk.symm ▸ (wall.pay d₀).1
    unfold y₁ at r
    simp only [r]
    exact ⟨same_state n (Stable.noEpoch base hh.array.rep z d bal δ π),.close d₀ t⟩
  have l := Nat.lt_of_not_ge d₀
  have h₀ := deferred cert env st due e₁₀ wall M mk n l
  have v := st.region env
  have e₀ := Event.touched cert v
  exact pending env n base l st.short (due.defer l).2.1 h₀
    (Ledger.scope cert.context.visit.now hh.placed hh.le (elder cert e₁₀ M)
      (fun _ a => (hh.stock _ a).stored))
    ⟨i,v.term cert.picked.source₁ (mem_union_right _ (δ.trim_sub e₀))⟩


end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
