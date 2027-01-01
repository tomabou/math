import FastLDMI.Blocking.Pipe.Tree.SyncPrice

/-! The successful branch retains a reference to its packet throughout reassembly. -/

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

theorem after_cost (bal : Curve.Balanced d) :
    let y₁ := successState θ x bal y s f report.value r₁ P z₁ rr B b z₂
    let v := afterWin θ x bal y s f (packet y s f) report.value r₁ P
      (chosenPacket y r₁ P i j) z₁ rr B b z₂
    v.value = ⟨y₁,chosenSet y r₁ P i j,1⟩ ∧
    v.cost ≤ (moving θ x bal y s f report.value r₁ P z₁).cost + 800*d.capacity+500 := by
  let e := chosenPacket y r₁ P i j
  have a := cert.context.visit.now
  have v := sync_price (P:=P) (s:=s) (z₁:=z₁) a.placed a.below a.le
  have t : mass e.idle ≤ d.capacity :=
    (mass_sublist (idle_sublist ..)).trans ((Nat.le_add_left ..).trans (a.placed.count.trans a.le))
  have l : mass rr ≤ d.capacity :=
    (Nat.le_add_left ..).trans (e₁.placed.count.trans (cert.date_bound e₁))
  let H := moving θ x bal y s f report.value r₁ P z₁
  have w := promote_time (m₀:=H.value) (T:=y.terms \ P) (B:=B) (b:=b) (z₀:=z₂)
    (n:=f.finish.date) t l
  obtain ⟨eq,cost⟩ := v
  change (synchronized d _ _ e.idle _ _).value = _ at eq
  change (synchronized d _ _ e.idle _ _).cost ≤ _ at cost
  have pc : chosenPacket y r₁ P i j = e := rfl
  simp only [afterWin,post,pc,eq]
  constructor
  · rw [promote_value]
    rfl
  unfold H moving at w
  unfold moving
  scalar_charges

end Hit

end
end FastLDMI.Blocking.Tree
