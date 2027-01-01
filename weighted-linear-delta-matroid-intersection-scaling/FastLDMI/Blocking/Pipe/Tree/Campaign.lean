import FastLDMI.Blocking.Pipe.Tree.CloseSpec

/-! Executable recursion with tests of the remaining goal and the head of the persistent stack. -/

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

def joined (S P : Finset (Fin N)) :=
  let u := tabulate (Bound.given N) fun i =>
    Result.mk (decide (i ∈ S ∨ i ∈ P)) (2*fetch1+2*test1+arith1+produce 1)
  Result.mk (MM.Schur.mask u.value) (callWith 2+u.cost+produce 1)

theorem joined_eq (S P : Finset (Fin N)) : joined S P = ⟨S ∪ P,11*N+11⟩ := by
  simp only [joined,MM.tabulate_uniform,MM.loopCost,Result.mk.injEq]
  exact ⟨by ext;simp [MM.Schur.mask],by scalar_charges⟩

def poll := fields 5+fields 3+readNode 2+test1+arith1

def settleTime (t : ℕ) := poll+callWith 4+t+produce 1

def advanceTime (move next combine : ℕ) :=
  poll+callWith 8+move+fields 3+arith1+callWith 8+next+callWith 2+combine+produce 1

inductive Campaign (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k : ℕ) (bal : Curve.Balanced d) :
    Chest d K → ℕ → SetOf d → ℕ → Prop
  | stop {y G} : G = 0 ∨ y.stack.path = [] →
      Campaign axis g θ x k bal y G (finalPart axis θ y G).value
        (settleTime (finalPart axis θ y G).cost)
  | step {y G v t S n} : G ≠ 0 → y.stack.path ≠ [] →
      ShiftRun axis g θ x k d.trail bal y v t →
      Campaign axis g θ x k bal v.next (G-v.gain) S n →
      Campaign axis g θ x k bal y G (joined v.used S).value
        (advanceTime t n (joined v.used S).cost)

theorem Campaign.unique (a : Campaign axis g θ x k bal y G S t)
    (b : Campaign axis g θ x k bal y G T n) : S = T ∧ t = n := by
  induction a generalizing T n with
  | stop e =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | step u v => exact (e.elim u v).elim
  | step u v h _ ih =>
    cases b with
    | stop e => exact (e.elim u v).elim
    | step _ _ l r =>
      obtain ⟨rfl,rfl⟩ := h.same l
      obtain ⟨rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl⟩

end
end FastLDMI.Blocking.Tree
