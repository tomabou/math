import FastLDMI.Blocking.Pipe.Wide.Direct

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

/-- Apply the diagonal correction, resume the cursors, rebuild the path,
then install the direct representation on the accumulated support. -/
def award (δ : Latch (Index d)) (θ : MM.Kernels) (x : Tools)
    (bal : Curve.Balanced d) (y : Chest d K) (Q : SetOf d) (s : Sheet d.capacity)
    (f : Forecast d.capacity K) (z : PacketInput d K) (ans : Answer d K)
    (r : Authority d.capacity K) (P : SetOf d) (parcel : Extract d.capacity K)
    (z₁ : Physical d.capacity K) (pkt : Physical.Packet K d.capacity)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity) (b : ℕ) (z₂ : Physical d.capacity K) :=
  let n := synchronized d y.terms P parcel.idle s z₁
  let u := Change.post θ (standard bal) 0 ans.cache s n.value.2.unused y.terms pkt
  let v := advance n.value.2 x bal z ans P u.value
  let a := promote v.value n.value.1 parcel rr B b z₂ f.finish.date
  let j := joined Q parcel.mask
  let h := remake δ θ j.value a.value.next
  Result.mk h.value (fields 5+fields 3+fields 3+callWith 6+n.cost+fields 2+
    fields 3+fields 3+fields 5+callWith 8+u.cost+callWith 7+v.cost+
    callWith 8+a.cost+fields 3+callWith 2+j.cost+callWith 4+h.cost+produce 1)

def awarded (δ : Latch (Index d)) (θ : MM.Kernels) (x : Tools)
    (bal : Curve.Balanced d) (y : Chest d K) (Q : SetOf d) (s : Sheet d.capacity)
    (f : Forecast d.capacity K) (ans : Answer d K) (r : Authority d.capacity K) (P : SetOf d)
    (i j : Index d) (z₁ : Physical d.capacity K) (pkt : Physical.Packet K d.capacity)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity) (b : ℕ) (z₂ : Physical d.capacity K) :=
  award δ θ x bal y Q s f (packet y s f) ans r P (chosenPacket y r P i j)
    z₁ pkt rr B b z₂

def winCost (corners recover packet rebuild award : ℕ) :=
  fields 5+fields 2+fields 3+fields 5+readNode 2+fields 3+fields 3+fields 4+
  callWith 3+corners+fields 2+callWith 6+recover+fields 3+callWith 4+packet+
  fields 2+callWith 11+rebuild+fields 4+callWith 19+award+produce 3

def shiftCost (t a m v : ℕ) :=
  fields 5+callWith 7+t+callWith 2+a+fields 2+callWith 4+m+callWith 13+v+produce 3

end
end FastLDMI.Blocking.Tree.Tier.Wide
