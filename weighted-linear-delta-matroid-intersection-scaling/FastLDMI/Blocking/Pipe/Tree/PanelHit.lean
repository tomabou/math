import FastLDMI.Blocking.Pipe.Tree.Hit

/-! Chronological correctness of the successful prefix, including the scans for the two source records. -/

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

theorem hit (h : report.value.choice = some (Ticket.bid (packet y s f).raw r₁,P))
    (a : Grant (packet y s f) pay₀ r₁ P) (b : WonAt (packet y s f) r₁ P)
    {ts us : List (Authority d.capacity K)} (e : f.claims = ts ++ r₁ :: us)
    (m : Rejected (packet y s f) ts) :
    ∃ i j X items, Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items := by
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
end FastLDMI.Blocking.Tree
