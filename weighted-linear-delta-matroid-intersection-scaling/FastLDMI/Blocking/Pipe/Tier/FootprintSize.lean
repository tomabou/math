import FastLDMI.Blocking.Pipe.Tier.Footprint

/-! Individual and aggregate clipped widths have the same endpoint bound. -/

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
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

theorem fee_union (δ : Latch (Index d)) (x : Disjoint Q U) :
    (δ.fees (Q ∪ U)).card = (δ.fees Q).card + (δ.fees U).card := by
  rw [show δ.fees (Q ∪ U) = δ.fees Q ∪ δ.fees U by ext;simp [Latch.fees];tauto]
  exact card_union_of_disjoint (x.mono δ.fees_sub δ.fees_sub)

theorem During.sub (x : During α g δ bal B y Q e) : e.mask ⊆ Q := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := x.track
  exact subset_union_right

theorem During.width (x : During α g δ bal B y Q e) (b : Block g α.matrix α.single α.pairs Q)
    (a : Sound α g δ p) :
    (δ.trim e.mask).card ≤ e.paid + 2*α.bound := by
  obtain ⟨Q₀,_,u,v,h,rfl,_⟩ := x.track
  have i := a.segmented.width Q₀ _ subset_union_left u b
  rw [union_sdiff_cancel_left (v.disjoint h.sub)] at i
  rw [x.stamp]
  exact i.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.segmented.bounded _)) _)

theorem During.ages (x : During α g δ bal B y Q e) : e.first ≤ e.last ∧ e.last ≤ y.cursor := by
  obtain ⟨_,_,_,_,_,_,v⟩ := x.track
  exact ⟨v.now.ages,v.now.last⟩

theorem Begin.replace (x : Begin α g Q A S T) (z : Alt B)
    (v : Arms.Agree A B (univ \ Q)) : Begin α g Q B S T := by
  obtain ⟨u,t,m,f⟩ := x.step.valid
  exact ⟨⟨x.step.before,z,x.step.sub,u,t,m,agree_chain f v⟩,x.block,x.single,x.ordinary,x.free⟩

theorem difference (Q U : SetOf d) : univ \ (Q ∪ U) = (univ \ Q) \ U := by ext;simp

theorem Begin.reach (x : Begin α g Q A S T) (v : Block g A S T U)
    (w : Partial A (univ \ Q) U B) (h : S₀ ⊆ S) (l : T₀ ⊆ T)
    (d₀ : S₀ ∪ T₀ ⊆ (univ \ Q) \ U) :
    Begin α g (Q ∪ U) B S₀ T₀ := by
  rw [←difference] at d₀
  exact ⟨x.step.join w,x.commit v,h.trans x.single,l.trans x.ordinary,d₀⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
