import FastLDMI.Blocking.Pipe.Tree.Launch

/-! In a failed period, the last live stack and all updates to the cursor tables are retained. -/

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

namespace Panel
variable (cert : Panel axis g A θ x k p quota C y c₀ f s t report pay₀)
include cert

theorem empty_value :
    (crop y f report.value).value = Movement.mk
      ⟨f.finish,y.scratch,y.terms,(truncate report.value y.terms (domain y.terms f.finish.path)).value,
        f.finish.date⟩ ∅ 0 := by
  have h := cert.plan.agenda.finish
  simp only [crop,(domainMask_spec h.placed h.physical h.le).1,writeSet_value,List.toFinset_nil]

theorem empty_cost :
    missTime (crop y f report.value).cost ≤
      (truncate report.value y.terms (domain y.terms f.finish.path)).cost + 600*d.capacity+300 := by
  have h := cert.plan.agenda.finish
  obtain ⟨w,b⟩ := domainMask_spec h.placed h.physical h.le
  have t := writeSet_time (N:=d.capacity) []
  rw [List.length_nil] at t
  simp only [missTime,crop,w]
  scalar_charges

theorem failed_flow (z : Archive.State d K) :
    Flow quota y ⟨f.finish,y.scratch,y.terms,z,f.finish.date⟩ 0 := by
  have e := cert.stage.agenda.space
  have w := cert.stage.prior.resident.before
  have r := (cert.plan.pace.initial rfl cert.pending).1
  have t := cert.plan.pace.slab cert.pending
  refine ⟨Nat.zero_le _,cert.stage.cursor,?_,?_,?_⟩ <;> simp only [space] <;> omega

end Panel

end
end FastLDMI.Blocking.Tree
