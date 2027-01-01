import FastLDMI.Blocking.Pipe.Tier.ChargeSqueeze

/-! Executions select between immediate settlement and a private low-rank append using only the running meter. -/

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

def debit (δ : Latch (Index d)) (θ : MM.Kernels) (π : Plan) (x : Curve.Schedule)
    (e : Label d) (z : Physical d.capacity K) (U : SetOf d) :=
  let v := δ.clip U
  let w := e.paid + v.value.2
  let a := if π.limit ≤ w then Cash.pay θ d.globalRank z v.value.1
    else Tall.batch θ π.seed x.base π.quarter z v.value.1
  Result.mk (w,a.value) (callWith 2+v.cost+fields 2+fields 5+fields 3+2*fetch1+arith1+test1+
    callWith 6+a.cost+produce 2)

def mural (θ : MM.Kernels) (π : Plan) (bal : Curve.Balanced d)
    (e : Label d) (w c : ℕ) (z : Physical d.capacity K)
    (table : Local d K) (s : Sheet d.capacity) (T R S : SetOf d) (pkt : Physical.Packet K d.capacity) :=
  if π.limit ≤ w then
    let v := Shadow.clear θ (standard bal) (d.localRank/2) e.load e.first c table s T S z
    let a := Change.post θ (standard bal) (d.localRank/2) v.value s R S pkt
    Result.mk a.value (fetch1+test1+fields 5+fetch1+arith1+callWith 11+v.cost+callWith 8+
      a.cost+produce 1)
  else
    let v := Front.deliver (standard bal) table 0 0 0 s R S pkt
    Result.mk v.value (fetch1+test1+callWith 9+v.cost+produce 1)

def add (e : Label d) (U : SetOf d) (w size : ℕ) : Label d :=
  ⟨e.mask ∪ U,w,size+e.load,e.first,e.last⟩

def wrap (δ : Latch (Index d)) (θ : MM.Kernels) (π : Plan) (x : Curve.Schedule)
    (bal : Curve.Balanced d) (s : Sheet d.capacity) (R S : SetOf d) (y : Chest d K)
    (e : Label d) (U : SetOf d) (w size : ℕ) :=
  let f := test1+fetch1+fields 5
  if π.limit ≤ w then
    let t := writeSet (N:=d.capacity) []
    let a : Label d := ⟨t.value,0,0,y.cursor,y.cursor⟩
    Result.mk (State.mk y a) (f+formNode 0+callWith 1+t.cost+produce 5+produce 2)
  else
    let q := joined e.mask U
    let a : Label d := ⟨q.value,w,size+e.load,e.first,e.last⟩
    let g := f+fields 5+callWith 2+q.cost+arith1+produce 5+arith1+test1
    if 4*π.limit < a.load then
      let v := squeeze δ θ π x bal s R S y a
      Result.mk v.value (g+callWith 10+v.cost+produce 1)
    else Result.mk (State.mk y a) (g+produce 2)


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
