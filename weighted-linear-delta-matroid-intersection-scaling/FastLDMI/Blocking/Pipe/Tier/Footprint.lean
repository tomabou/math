import FastLDMI.Blocking.Pipe.Tier.Epoch

/-! Bookkeeping of nested supports under partial pivots. -/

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

theorem Begin.start (g : Index d → Index d) (v : Alt α.matrix) :
    Begin α g ∅ α.matrix α.single α.pairs :=
  ⟨Partial.identity v _,⟨reg_empty _,∅,empty_subset _,∅,empty_subset _,Whole.empty _,by simp⟩,
    Subset.rfl,Subset.rfl,by simp⟩

theorem Begin.sub (u : Begin α g Q A S T) (m : R ⊆ T) : Begin α g Q A S R :=
  ⟨u.step,u.block,u.single,m.trans u.ordinary,(union_subset_union Subset.rfl m).trans u.free⟩

theorem Begin.region (v : Begin α g Q A S T) (a : Sound α g δ p) :
    Region g A S T δ (univ \ Q) :=
  ⟨a.segmented.sound.available v.step,(union_subset_iff.mp v.free).1,
    (union_subset_iff.mp v.free).2,⟨_,_,_,_,_,a.segmented,v.single,v.ordinary⟩,
    fun i m h => a.detached i m (v.single h)⟩

theorem Begin.disjoint (v : Begin α g Q A S T) (m : Block g A S T U) :
    Disjoint Q U := by
  obtain ⟨_,F,y,D,l,_,rfl⟩ := m
  exact disjoint_left.mpr fun i k t => (mem_sdiff.mp (v.free (union_subset_union y l t))).2 k

theorem Begin.commit (v : Begin α g Q A S T) (m : Block g A S T U) :
    Block g α.matrix α.single α.pairs (Q ∪ U) := by
  obtain ⟨r,F,y,D,l,w,rfl⟩ := m
  have reg := (v.step.reg ((union_subset_union y l).trans v.free)).mp r
  obtain ⟨_,J,h,H,c,t,q⟩ := v.block
  refine ⟨reg,J ∪ F,union_subset h (y.trans v.single),H ∪ D,union_subset c (l.trans v.ordinary),
    ?_,by rw [q];ext;simp;tauto⟩
  intro i b j e
  exact mem_union.mpr ((mem_union.mp b).imp (fun a => t _ a _ e) (fun a => w _ a _ e))

theorem Begin.width (v : Begin α g Q A S T) (a : Sound α g δ p) (m : Block g A S T U) :
    (δ.trim U).card ≤ (δ.fees U).card + 2*α.bound := by
  have w := a.segmented.width Q (Q ∪ U) subset_union_left v.block (v.commit m)
  rw [union_sdiff_cancel_left (v.disjoint m)] at w
  exact w.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.segmented.bounded _)) _)


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
