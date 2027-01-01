import FastLDMI.Blocking.Pipe.Tree.PanelHit

/-! The winning physical footprint stays in the original rows. Its flip returns the charged packet and pivoted physical table. -/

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

theorem range : Below p (chosenSet y r₁ P i j) := by
  have e := cert.panel.stage
  have c := cert.context
  exact cert.picked.inside c.visit.now.below (e.prior.habitat.below.mono cert.first.sub)

theorem swap :
    let u := chosenSet y r₁ P i j
    let a := flip θ d.globalRank f.finish.table u
    Flipped A u p d.globalRank f.finish.table a.value.1 a.value.2 :=
  flip_valid cert.panel.funds.permit cert.context.array cert.context.clear.alt
    cert.picked.reg cert.range cert.picked.occupation

theorem spare :
    f.finish.date + reserve r₁.tag.path ≤ space y + 2*quota := by
  have a := cert.panel.plan.pace.limit _ cert.issued
  have b := cert.commit.amount
  unfold space
  omega

theorem room :
    f.finish.date + jobSize (demands P r₁.tag.path) ≤ d.capacity := by
  have d := cert.spare.trans cert.panel.room
  have t := split_reserve P r₁.tag.path
  have v := jobs_cost (demands P r₁.tag.path)
  omega

theorem queue (v : Flipped A (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt) :
    Queue g A y.scratch k p d.globalRank f.finish.date (chosenSet y r₁ P i j)
      pkt f.finish.table z₁ (demands P r₁.tag.path) := by
  have z := cert.context
  have h := cert.panel.stage.prior.habitat
  exact cert.picked.queue v h.alt z.stock (z.visit.now.placed.widen le_rfl z.visit.now.future)
    z.visit.now.cap h.height h.rank cert.room

end Hit

end
end FastLDMI.Blocking.Tree
