import FastLDMI.Blocking.Pipe.Tree.SuccessRun

/-! Combining the physical pivot, restoration and scan work with the release of the physical buffer credits. -/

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

include v₁

theorem prices
    (f₀ : (flip θ d.globalRank f.finish.table (chosenSet y r₁ P i j)).value = (z₁,pkt))
    (h : a ≤ recoveryRate k d.capacity * (1+jobSize (demands P r₁.tag.path)))
    (bal : Curve.Balanced d) :
    let y₁ := successState θ x bal y s f report.value r₁ P z₁ rr B b z₂
    let cost := successCost θ x bal y s f report.value r₁ P i j z₁ rr B b z₂ a m
    cost + bank C y₁ ≤
      (moving θ x bal y s f report.value r₁ P z₁).cost + bank C y +
      recoveryRate k d.capacity*(jobSize (demands P r₁.tag.path)+1) +
      repairFee C k d.capacity*jobSize (demands P r₁.tag.path) +
      updates d C (chosenSet y r₁ P i j).card + 5000*(d.capacity+1) := by
  have z := cert.panel.stage
  have w := flip_price (U:=chosenSet y r₁ P i j) cert.panel.funds.permit cert.context.array
    cert.picked.occupation
  rw [f₀,potential_eq z.agenda.extend] at w
  have e := cert.bill_bound v₁ e₁
  have y₀ := (cert.after_cost e₁ bal).2
  have c := corners_time cert.picked.best.2.1.1 r₁.left
  rw [Nat.add_comm 1] at h
  simp only [successState,successCost,cert.current_bank v₁ e₁]
  unfold updates bank winTime
  have l : rebuildNil ≤ 100 := by decide
  simp only [Nat.mul_assoc] at e w ⊢
  scalar_charges

end Hit

end
end FastLDMI.Blocking.Tree
