import FastLDMI.Blocking.Pipe.Tree.SuccessVerified

/-! The certified success is realized by the closed charged transition. -/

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

namespace Hit
variable (cert : Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items)
include cert

theorem done :
    ∃ w n, ShiftRun axis g θ x k quota cert.panel.funds.rates.shape y w n ∧
      Checked g A x C k p quota cert.panel.funds.rates.shape y c₀ w n := by
  have h := cert.context
  have v := h.visit.now
  obtain ⟨a,r,d⟩ := cert.picked.recovered h.stock v.placed v.le
  have z := cert.swap
  obtain ⟨rr,B,b,z₂,m,e⟩ := (cert.queue z).rebuild axis cert.panel.funds.permit
  obtain ⟨c₁,s⟩ := cert.journal z
  exact ⟨_,_,cert.run e rfl r,cert.checked z e s rfl d⟩

end Hit

end
end FastLDMI.Blocking.Tree
