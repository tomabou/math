import FastLDMI.Blocking.Pipe.Tree.SuccessPresent

/-! The unused stack mask, reactivation pass and stack concatenation are linear scans. -/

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

theorem sync_price (a : Placed p b ll) (h : Below p S) (u : b ≤ d.capacity) :
    (synchronized d S P (idle P ll) s z₁).value = (S \ P,movedScreen s z₁ S P ll) ∧
    (synchronized d S P (idle P ll) s z₁).cost ≤ 550*d.capacity+200 := by
  obtain ⟨e,t⟩ := domainMask_spec (a.sublist (idle_sublist P ll))
    (h.mono (sdiff_subset (t:=P))) u
  simp only [synchronized,subtract_eq,e,movedScreen]
  exact ⟨trivial,by scalar_charges⟩

theorem promote_time (l : mass parcel.idle ≤ d.capacity) (r : mass rr ≤ d.capacity) :
    (promote m₀ T parcel rr B b z₀ n).cost ≤ 150*d.capacity+120 := by
  have t := collectAwake_time m₀.active parcel.idle.reverse
  rw [show mass parcel.idle.reverse = mass parcel.idle by simp [mass]] at t
  have v := (pushAll_eq (collectAwake m₀.active parcel.idle.reverse).value.reverse rr).2
  have y := mass_length rr
  simp only [promote]
  scalar_charges

end
end FastLDMI.Blocking.Tree
