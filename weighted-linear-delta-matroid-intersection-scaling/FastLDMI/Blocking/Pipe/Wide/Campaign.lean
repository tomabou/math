import FastLDMI.Blocking.Pipe.Wide.Last
import FastLDMI.Blocking.Pipe.Tree.Campaign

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
def advanceTime (move merge next combine : ℕ) :=
  poll+callWith 11+move+fields 3+callWith 2+merge+arith1+callWith 11+next+callWith 2+combine+produce 1

inductive Campaign (δ : Latch (Index d)) (ω : BandInput.Swift.Reader)
    (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Tools) (k : ℕ) (bal : Curve.Balanced d) :
    Chest d K → SetOf d → ℕ → SetOf d → ℕ → Prop
  | stop {y Q G} : G = 0 ∨ y.stack.path = [] →
      Campaign δ ω axis g θ x k bal y Q G (finalPart axis θ y G).value
        (settleTime (finalPart axis θ y G).cost)
  | step {y Q G v t S n} : G ≠ 0 → y.stack.path ≠ [] →
      ShiftRun δ ω axis g θ x k d.trail bal y Q v t →
      Campaign δ ω axis g θ x k bal v.next (joined Q v.used).value (G-v.gain) S n →
      Campaign δ ω axis g θ x k bal y Q G (joined v.used S).value
        (advanceTime t (joined Q v.used).cost n (joined v.used S).cost)

theorem Campaign.unique (sw : BandInput.Swift.Available ω) (a : Campaign δ ω axis g θ x k bal y Q G S t)
    (b : Campaign δ ω axis g θ x k bal y Q G T n) : S = T ∧ t = n := by
  induction a generalizing T n with
  | stop e =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | step u v => exact (e.elim u v).elim
  | step u v h _ ih =>
    cases b with
    | stop e => exact (e.elim u v).elim
    | step _ _ l r =>
      obtain ⟨rfl,rfl⟩ := h.same sw l
      obtain ⟨rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl⟩

end
end FastLDMI.Blocking.Tree.Tier.Wide
