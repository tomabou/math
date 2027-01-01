import FastLDMI.Blocking.Pipe.Wide.Panel

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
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
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}
namespace Panel
variable (cert : Panel axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀)
include cert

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

theorem hit (h : report.value.choice = some (Ticket.bid (packet y s f).raw r₁,P))
    (a : Grant (packet y s f) pay₀ r₁ P) (b : WonAt (packet y s f) r₁ P)
    {ts us : List (Authority d.capacity K)} (e : f.claims = ts ++ r₁ :: us)
    (m : Rejected (packet y s f) ts) :
    ∃ i j X items, Hit axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀ r₁ P i j X items := by
  have z := cert.stage
  have w := z.arrival
  have u := z.agenda.commit z.view w.paths m e
  obtain ⟨X,items,y₀,d⟩ := u.details
  have c := corners_ok b.2.1.1 r₁.left
  have q := u.ticket
  refine ⟨(corners y.terms P r₁.left).value.1,(corners y.terms P r₁.left).value.2,X,items,cert,h,a,b,by rw [e];simp,u,y₀,d,rfl,?_⟩
  change Drawn _ _ _ _ _ _ _ (sheetRaw s f.finish.table)
    (sheetRaw s f.finish.table r₁.left) (sheetRaw s f.finish.table r₁.right) _ _ _
  rw [q.1] at c
  rw [q.1,q.2]
  refine ⟨y₀.linked,y₀.covers.optimal w.upper w.paths ?_,c.1,c.2⟩
  rw [← q.1,← q.2]
  exact b

end Panel

end
end FastLDMI.Blocking.Tree.Tier.Wide
