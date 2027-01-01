import FastLDMI.Blocking.Pipe.Tree.PeriodDone

/-! On termination, materialize just the active terminal principal matrix from the buffered product. -/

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

def screenMatrix (θ : MM.Kernels) (z : Physical N K) (S : Finset (Fin N)) :=
  let a := flush θ z.table
  -- The entry and the two membership bits are read before multiplexing.
  let b := tabulate (Bound.given N) fun i =>
    tabulate (Bound.given N) fun j =>
      let v := a.value.base i j
      Result.mk (if i ∈ S ∧ j ∈ S then v else 0)
        (4*fetch1+2*test1+arith1+produce 1)
  Result.mk (Matrix.of b.value) (fields 2+callWith 2+a.cost+fields 2+callWith 2+b.cost+produce 1)

theorem last_matrix (v : Permit θ d.capacity d.globalRank C)
    (h : Arrayed z₀ A p d.globalRank) (r : d.globalRank ≤ d.capacity)
    (l : Below p S) (i j : Index d) :
    (screenMatrix θ z₀ S).value i j = if i ∈ S ∧ j ∈ S then A i j else 0 := by
  have w := h.room
  have e := flush_value v v.positive
    (show z₀.table.pending.length ≤ 2*d.capacity by omega)
  simp only [screenMatrix,e,MM.tabulate_uniform,Matrix.of_apply]
  split
  next u =>
    exact h.rep.column (f:=fun _ : Fin 1 => j) (fun a _ => h.originals j (l _ u.2) a) i 0
  rfl

theorem screen_valid (v : Permit θ d.capacity d.globalRank C)
    (h : Arrayed z₀ A p d.globalRank) (r : d.globalRank ≤ d.capacity)
    (l : Below p S) (a : Alt A) :
    Alt (screenMatrix θ z₀ S).value ∧
    ∀ T ⊆ S, Reg (screenMatrix θ z₀ S).value T ↔ Reg A T := by
  have t := last_matrix v h r l
  refine ⟨⟨fun i => by simp [t,a.diag],fun i j => ?_⟩,?_⟩
  · rw [t,t,a.skew i j]
    simp only [and_comm]
    split <;> simp_all only [↓reduceIte,neg_zero]
  exact fun _ s => reg_congr fun _ i _ j => (t _ _).trans (if_pos ⟨s i,s j⟩)

end
end FastLDMI.Blocking.Tree
