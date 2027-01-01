import FastLDMI.Blocking.Pipe.Tree.ForecastCost

/-! Growth and leaf projections preserve both semantics and paid computation. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

theorem ledger_step (u : t ≤ c*r) (w : b+r ≤ n) (y : j ≤ c*(n-(b+r)+1)) :
    t+j ≤ c*(n-b+1) := by
  rw [show n-b+1 = r+(n-(b+r)+1) by omega,mul_add]
  exact Nat.add_le_add u y

theorem Projected.grow (a : Habitat g A B k p q z₀ S (ll++[X]) b)
    (y : proceed quota acc X.size) (m : 2 < X.size)
    (u : Expanded axis g A B k p q b X.site.zone z₀ rr z₁ t)
    (j : Projected axis g A B k p q quota (acc+X.size) S (ll++rr) (b+X.size) z₁ f n) :
    Projected axis g A B k p q quota acc S (ll++[X]) b z₀
      (f.prepend X b) (growWork ll rr t+n) := by
  refine ⟨.grow y m u.run ?_,.grow (descent a u m) j.agenda,
    Pace.pop y j.pace j.agenda.le rfl (fun _ e => .inl e),
    ledger_step (grow_time u ll a.top.suits.size) j.agenda.le j.cost⟩
  rw [(pushAll_eq ll rr).1,← a.top.suits.size]
  exact j.run

theorem Projected.leaf (a : Habitat g A B k p q z₀ S (ll++[X]) b)
    (y : proceed quota acc X.size) (e : Coordinates.order axis X.site.zone = [u,v])
    (o : Ends g X u v)
    (j : Projected axis g A B k p q quota (acc+2) S ll (b+2) z₀ f n) :
    Projected axis g A B k p q quota acc S (ll++[X]) b z₀
      (f.post X ⟨ll,u,v,b⟩) (askWork+n) := by
  refine ⟨.leaf y o.size.le e j.run,.leaf a o j.agenda,?_ ,
    ledger_step (forecast_prices k N).2.2 j.agenda.le j.cost⟩
  refine Pace.pop (f:=f) (rr:=ll) y (by rw [o.size];exact j.pace) (by rw [o.size];exact j.agenda.le) rfl ?_
  · intro r h
    rcases List.mem_cons.mp (show r ∈ (Trial.ticket ⟨ll,u,v,b⟩)::f.claims from h) with rfl|w
    · exact .inr ⟨rfl,o.size⟩
    exact .inl w


end
end FastLDMI.Blocking.Tree
