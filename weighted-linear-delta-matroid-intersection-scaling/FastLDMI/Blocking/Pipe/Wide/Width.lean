import FastLDMI.Blocking.Pipe.Wide.Forward
import FastLDMI.Blocking.Pipe.Tier.FootprintSize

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
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} {r : ℕ} {z₂ : Physical d.capacity K}
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}

/-- A post hoc upper bound for both the extant and the temporary pending
buffers. Neither the peak function nor this bound is consulted during a run. -/
def width (α : Epoch.Source d K) (δ : Latch (Index d)) (Q : SetOf d) :=
  (δ.fees Q).card + 4*α.peak Q

theorem width_mono (e : Epoch.Sound α g δ p) (m : Q ⊆ U) :
    width α δ Q ≤ width α δ U := by
  unfold width
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (e.segmented.monotone m))
  exact card_le_card (filter_subset_filter _ m)

theorem width_single (e : Epoch.Sound α g δ p) (m : Block g α.matrix α.single α.pairs Q) :
    (δ.trim Q).card ≤ (δ.fees Q).card + 2*α.peak Q := by
  simpa using e.segmented.width ∅ Q (empty_subset _) (Block.nil ..) m

theorem width_full (e : Epoch.Sound α g δ p) (m : Block g α.matrix α.single α.pairs Q) :
    (δ.trim Q).card ≤ width α δ Q := by
  have := width_single e m
  unfold width
  omega

theorem width_pair (a : Epoch.Begin α g Q A S T) (e : Epoch.Sound α g δ p)
    (b : Block g A S T U) :
    (δ.trim Q).card + (δ.trim U).card ≤ width α δ (Q ∪ U) := by
  have i := e.segmented.width _ _ subset_union_left a.block (a.commit b)
  rw [union_sdiff_cancel_left (a.disjoint b)] at i
  have m := width_single e a.block
  have j := e.segmented.monotone (show Q ⊆ Q ∪ U from subset_union_left)
  rw [width,Epoch.fee_union δ (a.disjoint b)]
  omega


end
end FastLDMI.Blocking.Tree.Tier.Wide
