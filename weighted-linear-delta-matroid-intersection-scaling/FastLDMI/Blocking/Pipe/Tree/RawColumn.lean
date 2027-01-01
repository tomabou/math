import FastLDMI.Blocking.Pipe.Tree.CandidateOrder

/-! Every stored query has its actual value on every earlier physical port. -/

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

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

namespace Scene
variable (cert : Scene s S ll b n items p)
include cert

theorem from_source (x : X ∈ ll) (t : u ∈ X.band.full) (j : v ∈ S)
    (z : X.Stored z₀) (r : z₀.Represents A) : sheetRaw s z₀ u v = A v ⬝ᵥ X.vector u := by
  rw [sheet_apply,cert.active.source _ j,cert.column x t,if_pos]
  · exact Group.through z r t
  exact ⟨Nat.succ_pos _,X.stamp_le.trans (cert.limit x)⟩

theorem from_site (x : X ∈ ll) (t : u ∈ X.band.full) (y : Y ∈ ll) (j : v ∈ Y.band.via)
    (z : X.Stored z₀) (r : z₀.Represents A) :
    sheetRaw s z₀ u v = if Y.stamp < X.stamp then A Y.site.pivot ⬝ᵥ X.vector u else 0 := by
  obtain ⟨d,c,h⟩ := cert.row y
  rw [sheet_apply,(h _ j).1,cert.column x t]
  have a := X.stamp_le.trans ((cert.placed.limits _ x).2.trans c)
  by_cases b : Y.stamp < X.stamp
  · rw [if_pos b,if_pos (show opens _ _ from ⟨b,a⟩)]
    exact Group.through z r t
  rw [if_neg b,if_neg]
  exact fun h => b h.1

theorem duplicate (x : X ∈ ll) (i : u ∈ X.band.via) (j : v ∈ X.band.via) (z : Physical N K)
    (l : Fin N) : sheetRaw s z l u = sheetRaw s z l v := by
  obtain ⟨d,_,h⟩ := cert.row x
  rw [sheet_apply,sheet_apply,(h _ i).1,(h _ j).1]

end Scene

end
end FastLDMI.Blocking.Tree
