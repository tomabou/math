import FastLDMI.Blocking.Pipe.Tree.Residency

/-! Physical, scratch and diagonal tables at a search checkpoint. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

abbrev PacketInput (d : Curve.Sizes) (K : Type) :=
  BandInput d (Index d) (Index d) (Trial d.capacity K) K

structure Chest (d : Curve.Sizes) (K : Type) where
  stack : Stack d.capacity K
  scratch : Sq K d.capacity
  terms : SetOf d
  diagonal : Archive.State d K
  cursor : ℕ

def horizon (d : Curve.Sizes) (a : ℕ) : SetOf d :=
  univ.filter fun i => a ≤ i.val

@[simp] theorem mem_horizon {i : Index d} : i ∈ horizon d a ↔ a ≤ i.val := by simp [horizon]

structure Present (g : Index d → Index d) (A : Sq K d.capacity)
    (k p : ℕ) (bal : Curve.Balanced d) (y : Chest d K) (c : Archive.Context d K) : Prop where
  habitat : Habitat g A y.scratch k p d.globalRank y.stack.table y.terms y.stack.path y.stack.date
  resident : Residency A y.terms y.stack.path p y.cursor y.stack.date c.frame.A c.allowed
  ready : Ready y.diagonal bal c
  sources : c.frame.S = y.terms
  future : c.future = horizon d y.cursor

def packet (y : Chest d K) (s : Sheet d.capacity) (f : Forecast d.capacity K) :
    PacketInput d K :=
  ⟨f.finish.table.table,sheetLens s,f.claims,(ids d.capacity y.cursor f.finish.date).value,
    available s,y.terms,y.diagonal.active,y.diagonal.colors,y.diagonal.cache,y.diagonal.pages⟩

def prepare (y : Chest d K) (f : Forecast d.capacity K) :=
  let w := openSheet f y.terms
  let z := ids d.capacity y.cursor f.finish.date
  let u : PacketInput d K :=
    ⟨f.finish.table.table,sheetLens w.value.1,w.value.2,z.value,available w.value.1,
      y.terms,y.diagonal.active,y.diagonal.colors,y.diagonal.cache,y.diagonal.pages⟩
  Result.mk (w.value.1,u) (fields 5+fields 2+fields 3+callWith 2+w.cost+arith1+
    callWith 3+z.cost+fields 2+fields 4+fields 2+produce 10+produce 2)

end
end FastLDMI.Blocking.Tree
