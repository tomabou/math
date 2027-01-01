import FastLDMI.Blocking.Pipe.Tree.CompleteHit

/-! A nonempty checkpoint runs a complete deterministic, charged period and preserves an optimal completion. -/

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

theorem Panel.done (cert : Panel axis g A θ x k p quota C y c₀ f s t report pay₀) :
    ∃ w n, ShiftRun axis g θ x k quota cert.funds.rates.shape y w n ∧
      Checked g A x C k p quota cert.funds.rates.shape y c₀ w n := by
  have z := cert.stage
  rcases z.arrival.outcome z.prior.ready cert.funds.rates cert.proof with
    ⟨u,h,v⟩|⟨r,P,u,l,w,ts,us,e,n⟩
  · exact ⟨_,_,cert.scheduled (.miss u),cert.checked_miss h v⟩
  obtain ⟨i,j,X,items,k⟩ := cert.hit u l w e n
  exact k.done

theorem Present.run (axis : Axis (Index d)) (a : Budget d x θ C)
    (h : Present g A k p a.rates.shape y c₀)
    (pending : y.stack.path ≠ []) (room : space y + 2*quota ≤ d.capacity) :
    ∃ w n, ShiftRun axis g θ x k quota a.rates.shape y w n ∧
      Checked g A x C k p quota a.rates.shape y c₀ w n := by
  have r : space y ≤ d.capacity := (Nat.le_add_right ..).trans room
  obtain ⟨f,t,q⟩ := project axis quota 0 h.habitat r
  obtain ⟨s,v,e,c⟩ := h.prepare q.agenda
  obtain ⟨report,y₀,out,d₀⟩ := v.arrival.period h.ready a.rates a.base
  have m : Panel axis g A θ x k p quota C y c₀ f s t report out :=
    ⟨a,v,q,e,c,y₀,d₀,pending,room⟩
  exact m.done

end
end FastLDMI.Blocking.Tree
