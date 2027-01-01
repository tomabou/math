import FastLDMI.Blocking.Pipe.Tier.PeriodTotal

/-! The recursive controller carries the charged epoch state to the last step or to exhaustion. -/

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

def poll := fields 2+ fields 5+fields 3+readNode 2+test1+arith1

def settleTime (t : ℕ) := poll+callWith 4+t+produce 1

def advanceTime (move next combine : ℕ) :=
  poll+callWith 10+move+fields 3+arith1+callWith 10+next+callWith 2+combine+produce 1

inductive Campaign (δ : Latch (Index d)) (π : Plan) (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k : ℕ) (bal : Curve.Balanced d) :
    State d K → ℕ → SetOf d → ℕ → Prop
  | stop {y G} : G = 0 ∨ y.node.stack.path = [] →
      Campaign δ π axis g θ x k bal y G (finalPart axis θ y.node G).value
        (settleTime (finalPart axis θ y.node G).cost)
  | step {y G v t S n} : G ≠ 0 → y.node.stack.path ≠ [] →
      Period δ π axis g θ x k d.trail bal y v t →
      Campaign δ π axis g θ x k bal v.next (G-v.gain) S n →
      Campaign δ π axis g θ x k bal y G (joined v.used S).value
        (advanceTime t n (joined v.used S).cost)

theorem Campaign.unique (a : Campaign δ π axis g θ x k bal Y G S t)
    (b : Campaign δ π axis g θ x k bal Y G T n) : S = T ∧ t = n := by
  induction a generalizing T n with
  | stop e =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | step u v => exact (e.elim u v).elim
  | step u v h _ ih =>
    cases b with
    | stop e => exact (e.elim u v).elim
    | step _ _ l r =>
      obtain ⟨rfl,rfl⟩ := h.same l
      obtain ⟨rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
