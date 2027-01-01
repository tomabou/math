import FastLDMI.Blocking.Pipe.Tier.PhysicalStep

/-! A successful short step extends the logical epoch before the optional squeeze. -/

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

theorem deferred (M : Archive.State d K) (mk : M.cache = table)
    (n : Present g (Patch.corrected A pkt) k p bal (deliveredTo y r₁ P f M rr B b z₂) c₁)
    (l : w < π.limit) :
    During α g δ bal (Patch.corrected A pkt) (deliveredTo y r₁ P f M rr B b z₂)
      (Q ∪ chosenSet y r₁ P i j) (add e (chosenSet y r₁ P i j) w pkt.size) := by
  obtain ⟨Q₀,A₀,g₀,f₀,p₀,q₀,v⟩ := st.epoch.track
  have h := current cert v
  have d := st.start.disjoint (Event.block cert (st.region env))
  have t := due.turn.step
  have u := q₀ ▸ t
  rw [difference] at u
  have i₀ := p₀.join u
  obtain ⟨r,o,a,_⟩ := rewind_ok cert due e₁₀ h l
  have b₀ := mk.trans (wall.defer l).1
  refine ⟨?_,Q₀,A₀,g₀,f₀,i₀,?_,r,o,a,?_,?_⟩
  · simp only [add,fee_union δ (d.mono_left st.epoch.sub),←st.epoch.stamp,due.weight]
  · simp only [add,q₀,union_assoc]
  · intro lane
    have y₀ := h.lanes lane
    simp only [deliveredTo,add,b₀,Front.bottom,List.length_drop,Front.lift,List.length_append,
      Front.bundleOf_size,Nat.add_sub_add_left] at y₀ ⊢
    exact y₀
  simp only [deliveredTo,add,b₀]
  exact Ledger.adding h.now cert.context cert.picked (Event.area cert (st.region env))
    due.turn n.habitat (elder cert e₁₀ M)


end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
