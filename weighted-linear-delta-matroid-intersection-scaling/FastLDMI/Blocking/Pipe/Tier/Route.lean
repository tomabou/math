import FastLDMI.Blocking.Pipe.Tier.Procedure

/-! The local correction precedes survivor computation, while a possible rebuild of the epoch follows the survivor computation. -/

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

def award (δ : Latch (Index d)) (θ : MM.Kernels) (π : Plan) (x : Curve.Schedule)
    (bal : Curve.Balanced d) (y : Chest d K) (e : Label d) (s : Sheet d.capacity)
    (f : Forecast d.capacity K) (z : PacketInput d K) (ans : Answer d K)
    (r : Authority d.capacity K) (P : SetOf d) (parcel : Extract d.capacity K)
    (w : ℕ) (z₁ : Physical d.capacity K) (pkt : Physical.Packet K d.capacity)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity) (b : ℕ) (z₂ : Physical d.capacity K) :=
  let m := domainMask y.terms r.tag.path
  let n := synchronized d y.terms P parcel.idle s z₁
  let u := mural θ π bal e w f.finish.date f.finish.table ans.cache s m.value
    n.value.2.unused y.terms pkt
  let v := Combine.advance n.value.2 x bal z ans P u.value
  let a := promote v.value n.value.1 parcel rr B b z₂ f.finish.date
  let h := wrap δ θ π x bal s n.value.2.unused y.terms a.value.next e parcel.mask w pkt.size
  Result.mk h.value (fields 5+fields 4+fields 4+fields 3+callWith 2+m.cost+callWith 6+n.cost+
    fields 2+fields 3+fields 3+fields 2+fields 5+callWith 13+u.cost+callWith 7+v.cost+
    callWith 8+a.cost+fields 3+fields 3+callWith 13+h.cost+produce 1)

structure Step (d : Curve.Sizes) (K : Type) where
  next : State d K
  used : SetOf d
  gain : ℕ

def winCost (corners recover debit rebuild award : ℕ) :=
  fields 5+fields 2+fields 3+fields 5+readNode 2+fields 3+fields 3+fields 4+
  callWith 3+corners+fields 2+callWith 6+recover+fields 3+callWith 7+debit+
  fields 2+fields 2+callWith 12+rebuild+fields 4+callWith 21+award+produce 3

def missCost (cost : ℕ) := missTime cost + fields 3+produce 2+produce 3

def shiftCost (t a m v : ℕ) :=
  fields 2+fields 5+callWith 7+t+callWith 2+a+fields 2+callWith 3+m+callWith 13+v+produce 3


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
