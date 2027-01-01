import FastLDMI.Blocking.Pipe.Tree.Panel

/-! Dispatch execution extends to execution of the actual forecast and search. -/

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

theorem scheduled (h : Dispatch axis g θ x k cert.funds.rates.shape y s f
      (packet y s f) report.value move n) :
    ShiftRun axis g θ x k quota cert.funds.rates.shape y move
      (shiftTime t (prepare y f).cost report.cost n) :=
  .run cert.plan.run cert.formed cert.search h

theorem tallied {e : Archive.Context d K}
    (h : (packet y s f).volume (current (packet y s f)) pay₀ + e.frame.reserve ≤
      c₀.frame.reserve + 3*(packet y s f).ids.length + 2*(packet y s f).claims.length) :
    (packet y s f).volume (current (packet y s f)) pay₀ + e.frame.reserve ≤
      c₀.frame.reserve + 5*(f.finish.date-y.cursor) := by
  have b := cert.stage.prior.resident.before
  have a := cert.stage.agenda.orders
  refine h.trans ?_
  rw [cert.stage.length]
  change _ + 2*f.claims.length ≤ _
  omega

theorem covered :
    t ≤ costRate k d.capacity*(f.finish.date-y.cursor+1) := by
  have b := cert.stage.prior.resident.before
  exact cert.plan.cost.trans (Nat.mul_le_mul_left _ (by omega))

end Panel

end
end FastLDMI.Blocking.Tree
