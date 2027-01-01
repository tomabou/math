import FastLDMI.Blocking.Pipe.Tree.Slow

/-! If every trial failed, discard the speculative suffix in each cache and retain exactly the final stack. -/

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

abbrev Answer (d : Curve.Sizes) (K : Type) := BandInput.Reply d (Trial d.capacity K) K

structure Movement (d : Curve.Sizes) (K : Type) where
  next : Chest d K
  used : SetOf d
  gain : ℕ

def crop (y : Chest d K) (f : Forecast d.capacity K) (ans : Answer d K) :=
  let m := domainMask y.terms f.finish.path
  let j := truncate ans y.terms m.value
  let e := writeSet (N:=d.capacity) []
  let v : Chest d K := ⟨f.finish,y.scratch,y.terms,j.value,f.finish.date⟩
  Result.mk (Movement.mk v e.value 0)
    (fields 5+fields 2+fields 3+callWith 2+m.cost+callWith 3+j.cost+
      formNode 0+callWith 1+e.cost+produce 5+produce 3)

def synchronized (d : Curve.Sizes) (S P : SetOf d) (ll : List (Group d.capacity K))
    (s : Sheet d.capacity) (z : Physical d.capacity K) :=
  let t := Tree.subtract S P
  let m := domainMask t.value ll
  let j : Archive.Shift d (Index d) (Index d) K := ⟨z.table,sheetLens s,m.value⟩
  Result.mk (t.value,j) (callWith 2+t.cost+callWith 2+m.cost+fields 2+produce 3+produce 2)

end
end FastLDMI.Blocking.Tree
