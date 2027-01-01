import FastLDMI.Blocking.Pipe.Tier.Pass

/-! Uniform runtime book and proof-only data for a compressed sweep. -/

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

structure Label (d : Curve.Sizes) where
  mask : SetOf d
  paid : ℕ
  load : ℕ
  first : ℕ
  last : ℕ

structure Plan where
  seed : MM.Seed
  quarter : ℕ
  limit : ℕ

structure Source (d : Curve.Sizes) (K : Type) where
  matrix : Sq K d.capacity
  single : SetOf d
  pairs : SetOf d
  peak : SetOf d → ℕ
  bound : ℕ

structure Sound (α : Source d K) (g : Index d → Index d) (δ : Latch (Index d)) (p : ℕ) : Prop where
  segmented : Segmented g α.matrix α.single α.pairs δ α.peak α.bound
  below : Below p (α.single ∪ α.pairs)
  detached : ∀ i, δ.lock i → δ.arm i ∉ α.single

structure Begin (α : Source d K) (g : Index d → Index d) (Q : SetOf d) (A : Sq K d.capacity)
    (S T : SetOf d) : Prop where
  step : Partial α.matrix univ Q A
  block : Block g α.matrix α.single α.pairs Q
  single : S ⊆ α.single
  ordinary : T ⊆ α.pairs
  free : S ∪ T ⊆ univ \ Q

structure During (α : Source d K) (g : Index d → Index d) (δ : Latch (Index d))
    (bal : Curve.Balanced d) (B : Sq K d.capacity) (y : Chest d K) (Q : SetOf d)
    (e : Label d) : Prop where
  stamp : e.paid = (δ.fees e.mask).card
  track : ∃ Q₀ A, Block g α.matrix α.single α.pairs Q₀ ∧ Partial α.matrix univ Q₀ A ∧
    Partial A (univ \ Q₀) e.mask B ∧ Q = Q₀ ∪ e.mask ∧
    Hold bal e.load e.first e.last y.cursor A B y.terms y.stack.path y.stack.table y.diagonal.cache

structure Short (e : Label d) (π : Plan) : Prop where
  amount : e.load ≤ 4*π.limit
  low : e.paid ≤ π.limit

structure State (d : Curve.Sizes) (K : Type) where
  node : Chest d K
  epoch : Label d

def reset (d : Curve.Sizes) (c : ℕ) : Label d := ⟨∅,0,0,c,c⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
