import FastLDMI.Blocking.Pipe.Tree.LastBlock

/-! Reading an entire terminal matrix does not require a full-rank update. The global buffer has width at most the square root of its capacity. -/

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

def finalRate (N C : ℕ) := (1000*C+2000)*(N+1)^2

theorem last_cost {z : Physical N K} {Z : Finset (Fin N)}
    (a : Permit θ N q C) (e : z.table.pending.length ≤ q) (r : q ≤ N) :
    (screenMatrix θ z Z).cost + 1000 ≤ finalRate N C := by
  have y := flush_time a a.positive le_rfl (show z.table.pending.length ≤ 2*N by omega)
  have t := Nat.mul_le_mul_left (500*C) (Nat.add_le_add_left
    (Nat.mul_le_mul_left (N*q) e) (N*N))
  rw [Nat.mul_assoc N q q,a.root] at t
  simp only [screenMatrix,MM.tabulate_uniform,MM.loopCost,fetch1,pass1,callWith,sendArgs,fields,
    produce,returnArgs,store1,test1,arith1,finalRate]
  ring_nf at y t ⊢
  omega

def finalPart (axis : Axis (Index d)) (θ : MM.Kernels) (y : Chest d K) (goal : ℕ) :=
  let m := screenMatrix θ y.stack.table y.terms
  let u := Arms.Finish.solve θ axis m.value y.terms goal
  Result.mk u.value (fields 5+fields 3+callWith 3+m.cost+callWith 5+u.cost+produce 1)

def LastRule (axis : Axis (Index d)) (θ : MM.Kernels) (K : Type) [Field K] [DecidableEq K]
    (goal fee : ℕ) :=
  ∀ A : Sq K d.capacity, Alt A → ∀ S : SetOf d, ∀ g ≤ goal,
    let u := Arms.Finish.solve θ axis A S g
    (∃ k, Arms.Finish.Selected A S g u.value k) ∧ u.cost ≤ fee

end
end FastLDMI.Blocking.Tree
