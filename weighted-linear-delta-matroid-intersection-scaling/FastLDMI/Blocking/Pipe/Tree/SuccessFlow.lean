import FastLDMI.Blocking.Pipe.Tree.RenewedChest

/-! The rebuild never consumes more room than the committed groups. Only the uncommitted suffix needs extra space. -/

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

theorem date_bound : b ≤ d.capacity := by
  have k := cert.room
  have h := e₁.extent
  have r := e₁.small
  omega

theorem stock_bound (R : SetOf d) :
    reserve (Tree.retained R P r₁.tag.path ++ rr) + jobSize (demands P r₁.tag.path) <
      reserve y.stack.path := by
  have c := cert.commit
  have l := c.lower
  have w := c.amount
  have t₀ := (e₁.reservation R).2.2
  omega

theorem success_flow (z : Archive.State d K) :
    Flow quota y (deliveredTo y r₁ P f z rr B b z₂) 1 := by
  have t₀ := cert.stock_bound e₁ z.active
  have m := credit_bound (Tree.retained z.active P r₁.tag.path ++ rr) quota
  have q := (e₁.reservation z.active).2.1.trans cert.spare
  refine ⟨le_rfl,cert.panel.stage.cursor,?_,?_,?_⟩
  · simp only [deliveredTo]; omega
  · rw [mul_one];exact q
  simp only [deliveredTo,mul_one]
  omega

include v₁

theorem current_bank (z : Archive.State d K) :
    bank C (deliveredTo y r₁ P f z rr B b z₂) = potential C d.globalRank z₁ :=
  potential_eq e₁.extend

end Hit

end
end FastLDMI.Blocking.Tree
