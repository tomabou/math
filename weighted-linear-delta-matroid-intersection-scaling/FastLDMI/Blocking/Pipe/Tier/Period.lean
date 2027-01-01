import FastLDMI.Blocking.Pipe.Tier.Branch

/-! One complete bounded segment of the epoch-aware pipeline. -/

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

variable {D₁ D₂ : Step d K} {w : ℕ}

inductive Period (δ : Latch (Index d)) (π : Plan) (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k quota : ℕ) (bal : Curve.Balanced d)
    (y : State d K) : Step d K → ℕ → Prop
  | run {f t s z report move n} :
    Project axis g y.node.scratch k quota 0 y.node.stack f t →
    (prepare y.node f).value = (s,z) →
    z.Period x bal report →
    Branch δ π axis g θ x k bal y.node y.epoch s f z report.value move n →
    Period δ π axis g θ x k quota bal y move (shiftCost t (prepare y.node f).cost report.cost n)

theorem Period.same (u : Period δ π axis g θ x k quota bal Y D₁ m)
    (v : Period δ π axis g θ x k quota bal Y D₂ n) : D₁ = D₂ ∧ m = n := by
  cases u with
  | run a b c h =>
    cases v with
    | run q r t j =>
      obtain ⟨rfl,rfl⟩ := a.same q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (b.symm.trans r)
      obtain rfl := c.unique t
      obtain ⟨rfl,rfl⟩ := h.same j
      exact ⟨rfl,rfl⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
