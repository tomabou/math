import FastLDMI.Blocking.Pipe.Tree.Staged

/-! The next chronology satisfies all preconditions of the verified dynamic search. -/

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

theorem cursor : y.cursor ≤ f.finish.date :=
  r.prior.resident.before.trans r.agenda.le

theorem start : ∀ i ∈ y.terms, ∀ j ∈ available s \ y.terms, i < j := by
  intro i h j v
  obtain ⟨a,b⟩ := mem_sdiff.mp v
  have c := r.prior.habitat
  have z := r.filled.active_interval r.agenda.manifest r.agenda.finish.le a b
  apply Fin.lt_def.mpr
  refine (c.physical _ h).trans_le ?_
  by_cases e : j.val < y.stack.date
  · exact (c.placed.between c.le (z.2 e)).1
  exact c.placed.proper.trans (le_of_not_gt e)

theorem arrival : Archive.Arrival y.diagonal c₀ (packet y s f) := by
  have e := r.prior
  have a := r.agenda
  have c := a.finish.le
  refine ⟨rfl,rfl,rfl,rfl,e.sources.symm,a.finish.array.room,a.claim_count,?_,
    a.posted e.resident.before,r.view.upper _,r.start,r.view.contains,?_,
    e.resident.insertions a r.filled e.ready.reachable.2.1⟩
  · rw [r.length];omega
  rw [e.future]
  intro i h
  rw [packet,List.mem_toFinset,mem_ids r.cursor c] at h
  exact mem_horizon.mpr h.1

theorem fence (j : Scene s y.terms ll b f.finish.date items p) :
    Fence c₀ (packet y s f) (domain y.terms ll) (horizon d f.finish.date) := by
  refine ⟨j.restricted _,?_,?_⟩
  · rw [r.prior.future]
    exact fun _ h => mem_horizon.mpr (r.cursor.trans (mem_horizon.mp h))
  exact fun _ h _ w => Fin.lt_def.mpr
    (((j.placed.domain j.le j.below _ h).trans_le j.future).trans_le (mem_horizon.mp w))

end Staged

end
end FastLDMI.Blocking.Tree
