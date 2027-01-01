import FastLDMI.Blocking.Pipe.Tree.RunPrice

/-! Rejection entails a paid state transition, a strict reserve decrease, and preservation of every feasible continuation. -/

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

theorem checked_miss (h : pay₀.winner = none) (v : Rejected (packet y s f) f.claims) :
    Checked g A x C k p quota cert.funds.rates.shape y c₀ (crop y f report.value).value
      (shiftTime t (prepare y f).cost report.cost (missTime (crop y f report.value).cost)) := by
  have a := cert.stage
  have b := a.prior.ready
  have e := cert.funds.rates
  have w := a.arrival
  have r := a.fence (a.agenda.last a.view)
  obtain ⟨m,z⟩ := w.truncated b e cert.proof r h
  have p := w.rejection_charge b e cert.proof (domain y.terms f.finish.path)
  have q := a.agenda.rejected a.view w.paths v
  rw [cert.empty_value]
  refine ⟨cert.failed_flow _,⟨A,_,⟨a.agenda.finish,a.destination,m,rfl,rfl⟩,q.push,⟨?_⟩⟩⟩
  rw [a.length] at p
  refine ⟨_,_,_,p,Nat.zero_le _,cert.tallied z,?_⟩
  have r : bank C (Chest.mk f.finish y.scratch y.terms
      (truncate report.value y.terms (domain y.terms f.finish.path)).value f.finish.date) =
      bank C y := potential_eq a.agenda.extend
  simp only [traffic,r]
  refine run_price (paidJobs:=0) (remaining:=(truncate report.value y.terms
    (domain y.terms f.finish.path)).cost) cert.covered cert.overhead (by omega) (by omega) ?_ ?_
  · exact Nat.le_add_right .. 
  have i := cert.empty_cost
  omega

end Panel

end
end FastLDMI.Blocking.Tree
