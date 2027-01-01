import FastLDMI.Blocking.Pipe.Tier.Method

/-! At overflow, discard the uncommitted factors and recompute a single clipped update on the union. -/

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

def reload (e : Label d) (size cursor : ℕ) : Label d :=
  {e with load := size, last := cursor}

def peel (z : Physical d.capacity K) (h : ℕ) :=
  let a := Front.chop h z.table.pending
  Result.mk (Physical.mk (Buffer.mk z.table.base a.value.2) z.coeff)
    (fields 4+callWith 2+a.cost+fields 2+2*produce 2)

theorem peel_eq (z : Physical d.capacity K) (h : ℕ) :
    (peel z h).value = rewind h z ∧ (peel z h).cost ≤ 80*(h+1) := by
  have w := (Front.chopped h z.table.pending).2
  simp only [peel,(Front.chopped ..).1]
  exact ⟨rfl,by scalar_charges⟩

def squeeze (δ : Latch (Index d)) (θ : MM.Kernels) (π : Plan)
    (x : Curve.Schedule) (bal : Curve.Balanced d)
    (s : Sheet d.capacity) (R S : SetOf d) (y : Chest d K) (e : Label d) :=
  let v := peel y.stack.table e.load
  let w := δ.clip e.mask
  let q := Tall.batch θ π.seed x.base π.quarter v.value w.value.1
  let r := Front.deliver (standard bal) y.diagonal.cache e.load e.last y.cursor s R S q.value.2
  let z := restore y q.value.1 r.value
  let a := reload e q.value.2.size y.cursor
  Result.mk (State.mk z a)
    (fields 5+fields 3+fields 5+fields 3+callWith 2+v.cost+callWith 2+w.cost+fields 2+fields 2+
      callWith 6+q.cost+fields 2+fields 4+callWith 9+r.cost+fields 4+
      produce 3+produce 4+3*produce 5+produce 2)


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
