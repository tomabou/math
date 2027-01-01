import FastLDMI.Blocking.Pipe.Tier.Restricted

/-! Journal entries from residual and future row agreement alone. -/

namespace FastLDMI.Blocking.Tree.Tier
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

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

namespace Event
variable (cert : Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items)
  (region : Region g A y.terms (zones y.stack.path) δ V)
include cert region

variable (v₁ : Turn A δ V (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
include v₁

structure Readable (bal : Curve.Balanced d) (s : Sheet d.capacity)
    (R S : SetOf d) (cursor : ℕ) (pkt : Physical.Packet K d.capacity) (table₀ table : Local d K) : Prop where
  depth : Wall.height table d.localRank
  holds : ∀ j ∈ R \ S, ∀ i, i ∈ R ∨ cursor ≤ i.val → (standard bal).block i = (standard bal).block j →
    (∀ c, c < i → Change.difference s R S pkt i c = 0) →
    Wall.cell (standard bal) table j i = Wall.cell (standard bal) table₀ j i +
      Change.difference s R S pkt i j

theorem record (q : Readable cert.panel.funds.rates.shape s
    (domain (y.terms \ P) (idle P r₁.tag.path)) y.terms f.finish.date pkt report.value.cache table) :
    ∃ c₁, Statement x C cert.panel.funds.rates.shape y c₀ f s report r₁ P z₁
      (resume x cert.panel.funds.rates.shape y s f report.value r₁ P z₁ table) c₁ := by
  have r := cert.panel.stage
  have a := r.arrival
  have b := r.prior.ready
  have h := cert.panel.funds
  have t := cert.panel.proof
  have w := cert.won
  have l := follow cert region v₁
  have e := area cert region
  obtain ⟨R,g⟩ := Combine.admit_restricted a b h t w (r.fence cert.context.visit.now) l cert.grant q.depth
    (fun E du i hi live j hj p c => by
      have m := Change.monotone cert.context cert.picked e v₁ du hi live
      exact (q.holds _ hj i (.inl hi) p m).trans ((congrArg (·+_) c).trans
        (Change.entry cert.context cert.picked e v₁ du hi live hj)))
    (fun i h₀ hi j hj p => by
      rw [q.holds _ hj i (.inr (mem_horizon.mp h₀)) p (fun _ _ => Change.idle_row hi)]
      exact add_eq_left.mpr (Change.idle_row hi))
  obtain ⟨u,e⟩ := Combine.ready a b h t w g
  have m := Combine.success_charge a b h t w g
  rw [r.length] at m
  obtain ⟨_,E,y₀,_⟩ := a.rolled b h t w
  have z := l.2 _ y₀
  let L := resume x cert.panel.funds.rates.shape y s f report.value r₁ P z₁ table
  have i₀ : L.value.active = R \ (y.terms \ P) := u.active
  have t₀ : R = Active.survivors (packet y s f).raw E y.terms (domain y.terms r₁.tag.path) P
      (domain (y.terms \ P) (idle P r₁.tag.path)) := identical_paths u.reachable z.paths
  obtain ⟨y₁,y₂⟩ := live_bounds (S:=y.terms) (P:=P) (ll:=r₁.tag.path)
    (T:=R) u.reachable.2.1 u.reachable.1 i₀
  refine ⟨_,u.shrink y₁ y₂,rfl,rfl,rfl,rfl,⟨E,y₀,?_⟩,⟨_,m,cert.panel.tallied e⟩⟩
  exact i₀.trans (congrArg (fun R => R \ (y.terms \ P)) t₀)




end Event

end
end FastLDMI.Blocking.Tree.Tier
