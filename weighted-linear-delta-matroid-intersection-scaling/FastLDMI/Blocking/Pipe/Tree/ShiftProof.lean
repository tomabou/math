import FastLDMI.Blocking.Pipe.Tree.Follow

/-! Combining diagonal and off-diagonal turnover on the same successful core. -/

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

theorem journal (v : Flipped A (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt) :
    ∃ c₁, Journal x C cert.panel.funds.rates.shape y c₀ f s report r₁ P z₁
      (moving θ x cert.panel.funds.rates.shape y s f report.value r₁ P z₁) c₁ := by
  have r := cert.panel.stage
  have a := r.arrival
  have b := r.prior.ready
  have h := cert.panel.funds
  have t := cert.panel.proof
  have w := cert.won
  have l := cert.follow v
  obtain ⟨R,g⟩ := a.passage b h t w (r.fence cert.context.visit.now) l
    (r.slow cert.issued w) cert.grant
  obtain ⟨u,e⟩ := a.continued b h t w g
  have m := a.success_charge b h t w g
  rw [r.length] at m
  obtain ⟨_,E,y₀,_⟩ := a.rolled b h t w
  have z := l.2 _ y₀
  let L := moving θ x cert.panel.funds.rates.shape y s f report.value r₁ P z₁
  have i₀ : L.value.active = R \ (y.terms \ P) := u.active
  have t₀ : R = Active.survivors (packet y s f).raw E y.terms (domain y.terms r₁.tag.path) P
      (domain (y.terms \ P) (idle P r₁.tag.path)) := identical_paths u.reachable z.paths
  obtain ⟨y₁,y₂⟩ := live_bounds (S:=y.terms) (P:=P) (ll:=r₁.tag.path)
    (T:=R) u.reachable.2.1 u.reachable.1 i₀
  refine ⟨_,u.shrink y₁ y₂,rfl,rfl,rfl,rfl,⟨E,y₀,?_⟩,⟨_,m,cert.panel.tallied e⟩⟩
  exact i₀.trans (congrArg (fun R => R \ (y.terms \ P)) t₀)

end Hit

end
end FastLDMI.Blocking.Tree
