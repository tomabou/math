import FastLDMI.Blocking.Pipe.Tree.StageArrival

/-! Late identifiers lie beyond every nonzero of a winning update. -/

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

namespace Staged
variable (r : Staged g A k p bal y c₀ f s)
include r

theorem slow (h : r₁ ∈ f.claims) (w : WonAt (packet y s f) r₁ P) :
    Archive.Shift.Slow (packet y s f) r₁ P (horizon d f.finish.date) := by
  intro i v
  have c := mem_horizon.mp v
  have t := r.agenda.reported h
  have z := r.arrival.upper
  refine ⟨?_,z _ _ (le_of_lt (t.2.1.trans_le c)),z _ _ (le_of_lt (t.2.2.2.trans_le c))⟩
  intro j u
  refine Fin.lt_def.mpr (lt_of_lt_of_le ?_ c)
  by_cases m : j ∈ y.terms
  · exact ((r.prior.habitat.physical _ m).trans_le r.prior.habitat.placed.proper).trans_le r.agenda.le
  exact (r.filled.active_interval r.agenda.manifest r.agenda.finish.le
    (r.arrival.paths.2.1 (w.1 u)) m).1

theorem destination :
    Residency A y.terms f.finish.path p f.finish.date f.finish.date
      (packet y s f).raw (domain y.terms f.finish.path) := by
  have h := r.agenda.finish
  exact ⟨⟨_,[],(List.append_nil _).symm,h.placed,.nil le_rfl,rfl,
    (r.agenda.last r.view).reference (fun _ v => (h.stock _ v).stored) h.array.rep⟩⟩

end Staged

end
end FastLDMI.Blocking.Tree
