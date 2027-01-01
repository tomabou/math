import FastLDMI.Blocking.Pipe.Tree.Flow

/-! The common setup and work certificate of the two dispatch branches. -/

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

theorem Agenda.space {g : Fin N → Fin N} {A B : Sq K N} {S : Finset (Fin N)}
    {ll : List (Group N K)} {f : Forecast N K} {z₀ : Physical N K}
    (v : Agenda g A B k p q S ll b z₀ f) :
    f.finish.date + reserve f.finish.path ≤ b + reserve ll := by
  induction v with
  | stop h => exact le_rfl
  | grow d _ ih =>
    exact ih.trans (by have := d.total;omega)
  | @leaf ll X b z u v f a e j ih =>
    have t := leaf_funds ll e.size
    exact ih.trans (by omega)

structure Panel (axis : Axis (Index d)) (g : Index d → Index d)
    (A : Sq K d.capacity) (θ : MM.Kernels) (x : Curve.Schedule) (k p quota C : ℕ)
    (y : Chest d K) (c : Archive.Context d K) (f : Forecast d.capacity K) (s : Sheet d.capacity)
    (t : ℕ) (report : Result (Answer d K)) (out : (packet y s f).Log (current (packet y s f))) :
    Prop where
  funds : Budget d x θ C
  stage : Staged g A k p funds.rates.shape y c f s
  plan : Projected axis g A y.scratch k p d.globalRank quota 0 y.terms
    y.stack.path y.stack.date y.stack.table f t
  formed : (prepare y f).value = (s,packet y s f)
  overhead : (prepare y f).cost ≤ 600*d.capacity+300
  search : (packet y s f).Period x funds.rates.shape report
  proof : (packet y s f).Certified x funds.rates.shape C (current (packet y s f)) report out
  pending : y.stack.path ≠ []
  room : space y + 2*quota ≤ d.capacity

end
end FastLDMI.Blocking.Tree
