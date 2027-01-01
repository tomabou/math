import FastLDMI.Blocking.Pipe.Tier.Statement

/-! Size, support and regularity guarantees for a compressed physical step. -/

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

namespace Event
variable (cert : Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items)
  (region : Region g A y.terms (zones y.stack.path) δ V)
include cert region

theorem area : Region g A y.terms (zones (r₁.tag.path++[X])) δ V := region.sub cert.first.sub

theorem active : chosenSet y r₁ P i j ⊆ V :=
  (area cert region).live cert.picked

theorem touched : i ∈ δ.trim (chosenSet y r₁ P i j) :=
  region.term cert.picked.source₁ (mem_union_left _ (mem_insert_self _ _))

theorem used : (δ.trim (chosenSet y r₁ P i j)).Nonempty := ⟨_,touched cert region⟩

theorem trimmed : Reg A (δ.trim (chosenSet y r₁ P i j)) :=
  (region.sound.trim_ok cert.context.clear.alt (active cert region)).mpr cert.picked.reg

theorem below : Below p (δ.trim (chosenSet y r₁ P i j)) := cert.range.mono δ.trim_sub

theorem block : Block g A y.terms (zones y.stack.path) (chosenSet y r₁ P i j) :=
  ⟨cert.picked.reg,_,insert_subset cert.picked.source₁ (singleton_subset_iff.mpr cert.picked.source₂),
    _,cert.picked.result.1.1.trans cert.first.sub,cert.picked.result.1.2.1,rfl⟩

theorem flip_ok
    (v : Flipped A (δ.trim (chosenSet y r₁ P i j)) p d.globalRank f.finish.table z₁ pkt) :
    Turn A δ V (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt :=
  turn region.sound (active cert region) cert.context.clear.alt v

theorem substitute :
    let a := flip θ d.globalRank f.finish.table (δ.trim (chosenSet y r₁ P i j))
    Turn A δ V (chosenSet y r₁ P i j) p d.globalRank f.finish.table a.value.1 a.value.2 :=
  flip_ok cert region (flip_valid cert.panel.funds.permit cert.context.array cert.context.clear.alt
    (trimmed cert region) (below cert region) (used cert region))

end Event

end
end FastLDMI.Blocking.Tree.Tier
