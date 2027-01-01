import FastLDMI.Blocking.Pipe.Tree.ProjectedGrowth

/-! Termination by strict decrease of site potential, independently of rank outcomes. -/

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

theorem leaf_funds (ll : List (Group N K)) (e : X.size = 2) :
    reserve ll + 2 ≤ reserve (ll++[X]) := by
  simp [reserve_append,reserve_cons,e]
  exact Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)

theorem project (axis : Axis (Fin N)) (quota acc : ℕ)
    (a : Habitat g A B k p q z₀ S ll b) (room : b + reserve ll ≤ N) :
    ∃ f t, Projected axis g A B k p q quota acc S ll b z₀ f t := by
  induction h : reserve ll using Nat.strong_induction_on generalizing acc b z₀ ll with
  | h r ih =>
    rcases all_last ll with rfl|⟨l,X,rfl⟩
    · exact ⟨_,_,.nil,.stop a,.nil ..,by simpa [Forecast.empty] using (forecast_prices k N).1⟩
    by_cases d : proceed quota acc X.size
    · by_cases e : 2 < X.size
      · have v := mass_cost (l++[X])
        simp only [mass_app,mass_cons,mass_nil] at v
        have y : b+X.size ≤ N := by omega
        obtain ⟨rr,w,t,u⟩ := a.split y axis
        have price := (descent a u e).total
        obtain ⟨_,_,j⟩ := ih (reserve (l++rr)) (by omega) (acc+X.size)
          (a.descent u y) (by omega) rfl
        exact ⟨_,_,j.grow a d e u⟩
      obtain ⟨u,v,s,o⟩ := a.top.ends (le_of_not_gt e) axis
      have price := leaf_funds l o.size
      obtain ⟨_,_,j⟩ := ih (reserve l) (by omega) (acc+2) (a.drop (by omega)) (by omega) rfl
      exact ⟨_,_,j.leaf a d s o⟩
    exact ⟨_,_,.halt d,.stop a,.empty d ..,
      by simpa [Forecast.empty] using (forecast_prices k N).2.1⟩

end
end FastLDMI.Blocking.Tree
