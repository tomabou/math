import FastLDMI.Blocking.Pipe.Tree.Journal

/-! Every virtual entry required by the shifted archive agrees with the pivoted physical array. -/

namespace FastLDMI.Blocking.Tree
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

namespace Hit
variable (cert : Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items)
include cert

theorem follow (v : Flipped A (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt) :
    (movedScreen s z₁ y.terms P r₁.tag.path).MayFollow (packet y s f) r₁ P
      (domain y.terms r₁.tag.path) := by
  have y₀ := cert.context
  exact ⟨v.array.room,fun _ w =>
    y₀.visit.now.after cert.picked w v.alt v.pivot
      (fun _ m => v.stored (y₀.stock _ (mem_idle.mp m).1).stored) v.array.rep⟩

theorem association (v : Flipped A (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
    (R : SetOf d) :
    Interactions (sheetRaw s z₁) (y.terms \ P) (Patch.corrected A pkt)
      (Tree.retained R P r₁.tag.path) := by
  have c := cert.context
  have h := c.visit.now.reference (fun _ m => v.stored (c.stock _ m).stored) v.array.rep
  exact h.restrict sdiff_subset (retained_sub ..).subset

end Hit

end
end FastLDMI.Blocking.Tree
