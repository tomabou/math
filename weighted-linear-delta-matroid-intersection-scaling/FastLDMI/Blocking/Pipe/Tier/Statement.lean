import FastLDMI.Blocking.Pipe.Tier.Admit

/-! General contracts for the new active table and the two kinds of physical storage. -/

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

def resume (x : Curve.Schedule) (bal : Curve.Balanced d)
    (y : Chest d K) (s : Sheet d.capacity) (f : Forecast d.capacity K) (ans : Answer d K)
    (r : Authority d.capacity K) (P : SetOf d) (z₁ : Physical d.capacity K) (table : Local d K) :=
  Combine.advance (movedScreen s z₁ y.terms P r.tag.path) x bal (packet y s f) ans P table

structure Reflects (bal : Curve.Balanced d) (s : Sheet d.capacity)
    (R S : SetOf d) (pkt : Physical.Packet K d.capacity) (table₀ table : Local d K) : Prop where
  depth : Wall.height table d.localRank
  holds : ∀ j ∈ R \ S, ∀ i, (standard bal).block i = (standard bal).block j →
    (∀ c, c < i → Change.difference s R S pkt i c = 0) →
    Wall.cell (standard bal) table j i = Wall.cell (standard bal) table₀ j i +
      Change.difference s R S pkt i j

structure Statement (x : Curve.Schedule) (C : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) (c : Archive.Context d K) (f : Forecast d.capacity K) (s : Sheet d.capacity)
    (report : Result (Answer d K)) (r : Authority d.capacity K) (P : SetOf d)
    (z₁ : Physical d.capacity K) (next : Result (Archive.State d K)) (c₁ : Archive.Context d K) :
    Prop where
  ready : Ready next.value bal c₁
  allowed : c₁.allowed = domain (y.terms \ P) (retained next.value.active P r.tag.path)
  source : c₁.frame.S = y.terms \ P
  future : c₁.future = horizon d f.finish.date
  raw : c₁.frame.A = sheetRaw s z₁
  pivot : ∃ E, Route.Dual (packet y s f).raw y.terms P
      ((packet y s f).raw r.left) ((packet y s f).raw r.right) E ∧
    next.value.active = livePart (packet y s f).raw E y.terms P r.tag.path
  cost : ∃ v, Combine.Invoice x C y.diagonal next.value
    (report.cost+next.cost+1000*d.capacity) (f.finish.date-y.cursor) v ∧
    v + c₁.frame.reserve ≤ c.frame.reserve + 5*(f.finish.date-y.cursor)

end
end FastLDMI.Blocking.Tree.Tier
