import FastLDMI.Blocking.Pipe.Tree.AfterPrice

/-! Recover, pivot and rebuild comprise one deterministic transition with the indicated success time. -/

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

variable {z₂ : Physical d.capacity K}
    (v₁ : Flipped A (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
    (e₁ : Renewed axis θ g A y.scratch k p d.globalRank f.finish.date C (chosenSet y r₁ P i j)
      pkt z₁ (demands P r₁.tag.path) rr B b z₂ m)
include e₁

theorem run
    (f₀ : (flip θ d.globalRank f.finish.table (chosenSet y r₁ P i j)).value = (z₁,pkt))
    (r : Recover r₁.tag.path P r₁.tag.left r₁.tag.right i j (chosenPacket y r₁ P i j) a) :
    let bal := cert.panel.funds.rates.shape
    let y₁ := successState θ x bal y s f report.value r₁ P z₁ rr B b z₂
    let cost := successCost θ x bal y s f report.value r₁ P i j z₁ rr B b z₂ a m
    ShiftRun axis g θ x k quota bal y ⟨y₁,chosenSet y r₁ P i j,1⟩
      (shiftTime t (prepare y f).cost report.cost cost) := by
  have h := @Dispatch.win K _ _ d axis g θ x k cert.panel.funds.rates.shape y s f
    (packet y s f) report.value (Ticket.bid (packet y s f).raw r₁) P i j
    (chosenPacket y r₁ P i j) a z₁ pkt rr B b z₂ m cert.response cert.indices r f₀ e₁.run
  dsimp only [Ticket.bid] at h
  rw [(cert.after_cost e₁ _).1] at h
  exact cert.panel.scheduled h

include v₁

theorem bill_bound :
    m ≤ repairFee C k d.capacity * jobSize (demands P r₁.tag.path) +
      2400*C*(d.capacity*d.globalRank*(chosenSet y r₁ P i j).card) + rebuildNil := by
  have h : jobSize (demands P r₁.tag.path) ≤ d.capacity :=
    (Nat.le_add_left ..).trans cert.room
  refine e₁.time.trans ((bill_total h).trans ?_)
  rw [v₁.size]
  unfold repairFee packetFee
  exact le_of_eq (by ring)

end Hit

end
end FastLDMI.Blocking.Tree
