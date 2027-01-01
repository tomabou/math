import FastLDMI.Blocking.Pipe.Tree.CostLabels

/-! Global credits for one period. The forecast charges only newly exposed slots. The physical scratch table uses a separate reserve. -/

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

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (current (packet y s f))}

def volumePrice (C k N : ℕ) :=
  costRate k N + recoveryRate k N + (202000*C+2*expense k+1000)*(N+1) + 10000*(N+1)

def space (y : Chest d K) := y.stack.date + reserve y.stack.path

def bank (C : ℕ) (y : Chest d K) := potential C d.globalRank y.stack.table

def updates (d : Curve.Sizes) (C count : ℕ) := 6000*C*(d.capacity*d.globalRank*count)

def traffic (y y₁ : Chest d K) :=
  (y₁.cursor-y.cursor) + (reserve y.stack.path-reserve y₁.stack.path) + 1

structure Flow (quota : ℕ) (y y₁ : Chest d K) (gain : ℕ) : Prop where
  small : gain ≤ 1
  monotone : y.cursor ≤ y₁.cursor
  progress : reserve y₁.stack.path < reserve y.stack.path
  slots : space y₁ ≤ space y + 2*quota*gain
  money : quota + credit quota y₁.stack.path ≤
    2*(y₁.cursor-y.cursor) + credit quota y.stack.path + 2*quota*gain

structure Charged (x : Curve.Schedule) (C k : ℕ) (y y₁ : Chest d K)
    (c c₁ : Archive.Context d K) (time gain count : ℕ) : Prop where
  total : ∃ diag vol labels,
    Consumption x C y.diagonal y₁.diagonal diag (y₁.cursor-y.cursor) vol gain labels ∧
    labels ≤ 3*count ∧
    vol + c₁.frame.reserve ≤ c.frame.reserve + 5*(y₁.cursor-y.cursor) ∧
    time + bank C y₁ ≤ diag + bank C y +
      volumePrice C k d.capacity * traffic y y₁ + updates d C count

structure Checked (g : Index d → Index d) (A : Sq K d.capacity)
    (x : Curve.Schedule) (C k p quota : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) (c : Archive.Context d K) (v : Movement d K) (time : ℕ) : Prop where
  flow : Flow quota y v.next v.gain
  renewed : ∃ B c₁, Present g B k p bal v.next c₁ ∧
    Push g A y.terms (zones y.stack.path) B v.next.terms (zones v.next.stack.path) v.used v.gain ∧
    Charged x C k y v.next c c₁ time v.gain v.used.card

end
end FastLDMI.Blocking.Tree
