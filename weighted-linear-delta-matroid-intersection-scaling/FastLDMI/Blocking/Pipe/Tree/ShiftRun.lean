import FastLDMI.Blocking.Pipe.Tree.Dispatch

/-! One complete period consists of forecasting, opening the packet, the dynamic search, and one response. -/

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

def shiftTime (a b c e : ℕ) :=
  fields 5+callWith 7+a+callWith 2+b+fields 2+callWith 3+c+callWith 11+e+produce 3

inductive ShiftRun (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k quota : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) : Movement d K → ℕ → Prop
  | run {f t s z report move n} :
    Project axis g y.scratch k quota 0 y.stack f t →
    (prepare y f).value = (s,z) →
    z.Period x bal report →
    Dispatch axis g θ x k bal y s f z report.value move n →
    ShiftRun axis g θ x k quota bal y move (shiftTime t (prepare y f).cost report.cost n)

theorem ShiftRun.same (u : ShiftRun axis g θ x k quota bal y move m)
    (v : ShiftRun axis g θ x k quota bal y move₁ n) : move = move₁ ∧ m = n := by
  cases u with
  | run a b c h =>
    cases v with
    | run q r t j =>
      obtain ⟨rfl,rfl⟩ := a.same q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (b.symm.trans r)
      obtain rfl := c.unique t
      obtain ⟨rfl,rfl⟩ := h.same j
      exact ⟨rfl,rfl⟩

end
end FastLDMI.Blocking.Tree
