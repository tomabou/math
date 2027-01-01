import FastLDMI.Blocking.Pipe.Tree.WinPrice

/-! Endpoint, cost and strict progress certificates for the successful branch. -/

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

variable {c₁ : Archive.Context d K}
  (receipt : Journal x C cert.panel.funds.rates.shape y c₀ f s report r₁ P z₁
    (moving θ x cert.panel.funds.rates.shape y s f report.value r₁ P z₁) c₁)
include v₁ receipt

theorem checked
    (f₀ : (flip θ d.globalRank f.finish.table (chosenSet y r₁ P i j)).value = (z₁,pkt))
    (h : a ≤ recoveryRate k d.capacity * (1+jobSize (demands P r₁.tag.path))) :
    let bal := cert.panel.funds.rates.shape
    let y₁ := successState θ x bal y s f report.value r₁ P z₁ rr B b z₂
    let cost := successCost θ x bal y s f report.value r₁ P i j z₁ rr B b z₂ a m
    Checked g A x C k p quota bal y c₀ ⟨y₁,chosenSet y r₁ P i j,1⟩
      (shiftTime t (prepare y f).cost report.cost cost) := by
  let ρ := cert.panel.funds.rates.shape
  let v := moving θ x ρ y s f report.value r₁ P z₁
  obtain ⟨vol,q,l⟩ := receipt.cost
  have r := cert.picked.labels (cert.queue v₁)
  refine ⟨cert.success_flow e₁ _,⟨_,_,cert.next v₁ e₁ receipt,cert.advancing v₁ e₁ receipt,
    ⟨⟨_,vol,_,q,r,l,?_⟩⟩⟩⟩
  have w := cert.stock_bound e₁ v.value.active
  refine run_price cert.panel.covered cert.panel.overhead ?_ ?_ (Nat.le_add_right ..)
    (cert.prices v₁ e₁ f₀ h ρ)
  · simp only [traffic,successState,deliveredTo];omega
  simp only [traffic,successState,deliveredTo]
  unfold v ρ at w
  omega

end Hit

end
end FastLDMI.Blocking.Tree
