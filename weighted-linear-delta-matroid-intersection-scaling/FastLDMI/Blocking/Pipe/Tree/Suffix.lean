import FastLDMI.Blocking.Pipe.Tree.External

/-! Clipped local columns vanish on their full time suffix, before and after a physical update. -/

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

variable {l₀ r₀ : Fin N → K} {Z : Table N K} {i j : Fin N}

theorem zero_tail (x : X ∈ ll) (t : u ∈ X.band.via) (e : X.stamp ≤ v.val)
    (z : Physical N K) : sheetRaw s z u v = 0 := by
  rcases le_total u v with d|d
  · exact cert.active.upper z u v d
  have h := cert.limit x
  have l : v ∈ X.band.via :=
    (Group.via h _).mpr ⟨e,(Fin.le_def.mp d).trans_lt ((Group.via h _).mp t).2⟩
  obtain ⟨w,_,q⟩ := cert.row x
  rw [sheet_apply,(q _ l).1,cert.column x (TF.Band.mem t),if_neg]
  exact fun a => lt_irrefl _ a.1

theorem forward (e : Route.Dual (sheetRaw s z₀) S P l₀ r₀ Z)
    (y : Best (sheetRaw s z₀) S (domain S ll) P l₀ r₀)
    (t : Live (sheetRaw s z₀) Z S (domain S ll) P i)
    (x : X ∈ ll) (u₀ : u ∈ X.band.via) (w : X.stamp ≤ i.val) :
    Z i ⬝ᵥ sheetRaw s z₀ u = 0 := by
  apply (t.later y e (cert.active.upper z₀)).suffix e
  intro j _ d
  exact cert.zero_tail x u₀ (w.trans (Fin.le_def.mp d)) z₀

end Scene

end
end FastLDMI.Blocking.Tree
