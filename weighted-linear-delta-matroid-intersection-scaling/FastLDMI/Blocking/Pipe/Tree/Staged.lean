import FastLDMI.Blocking.Pipe.Tree.Chest

/-! Preparing a signal window always uses the actual columns of its forecast. -/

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

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

structure Staged (g : Index d → Index d) (A : Sq K d.capacity)
    (k p : ℕ) (bal : Curve.Balanced d) (y : Chest d K) (c : Archive.Context d K)
    (f : Forecast d.capacity K) (s : Sheet d.capacity) : Prop where
  prior : Present g A k p bal y c
  agenda : Agenda g A y.scratch k p d.globalRank y.terms y.stack.path y.stack.date y.stack.table f
  filled : Materialized s y.terms f.columns

theorem Present.prepare (e : Present g A k p bal y c₀)
    (a : Agenda g A y.scratch k p d.globalRank y.terms y.stack.path y.stack.date y.stack.table f) :
    ∃ s, Staged g A k p bal y c₀ f s ∧
      (Tree.prepare y f).value = (s,packet y s f) ∧
      (Tree.prepare y f).cost ≤ 600*d.capacity+300 := by
  have r := e.resident.before.trans a.le
  have l := a.finish.le
  have w := issueIds_spec (show y.cursor+(f.finish.date-y.cursor) ≤ d.capacity by omega)
  have u := openSheet_time a
  refine ⟨_,⟨e,a,materialized a⟩,?_,?_⟩
  · simp only [Tree.prepare,openSheet_value,packet]
  have i := w.2.1
  simp only [Tree.prepare,ids]
  scalar_charges

theorem Staged.view (r : Staged g A k p bal y c₀ f s) :
    View s y.terms y.stack.path y.stack.date f.columns :=
  r.filled.view r.agenda.manifest r.prior.habitat.physical

theorem Staged.length (r : Staged g A k p bal y c₀ f s) :
    (packet y s f).ids.length = f.finish.date-y.cursor := by
  have i := r.prior.resident.before.trans r.agenda.le
  have h := r.agenda.finish.le
  exact (issueIds_spec (show y.cursor+(f.finish.date-y.cursor) ≤ d.capacity by omega)).1

end
end FastLDMI.Blocking.Tree
