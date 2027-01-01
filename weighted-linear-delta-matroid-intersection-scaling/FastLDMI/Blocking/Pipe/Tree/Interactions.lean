import FastLDMI.Blocking.Pipe.Tree.RawColumn

/-! Port interactions depend only on timestamps and physical vectors, and restrict to any surviving groups. -/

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

variable {M₀ M₁ : Table N K}

structure Interactions (M₀ : Table N K) (S : Finset (Fin N))
    (A : Sq K N) (ll : List (Group N K)) : Prop where
  source : ∀ X ∈ ll, ∀ i ∈ X.band.full, ∀ j ∈ S, M₀ i j = A j ⬝ᵥ X.vector i
  site : ∀ X ∈ ll, ∀ i ∈ X.band.full, ∀ Y ∈ ll, ∀ j ∈ Y.band.via,
    M₀ i j = if Y.stamp < X.stamp then A Y.site.pivot ⬝ᵥ X.vector i else 0

theorem Scene.reference (c : Scene s S ll b n items p)
    (z : ∀ X ∈ ll, X.Stored z₀) (r : z₀.Represents A) :
    Interactions (sheetRaw s z₀) S A ll :=
  ⟨fun _ a _ i _ j => c.from_source a i j (z _ a) r,
    fun _ a _ i _ e _ j => c.from_site a i e j (z _ a) r⟩

theorem Interactions.restrict (h : Interactions M₀ S A ll) (u : T ⊆ S)
    (v : rr ⊆ ll) : Interactions M₀ T A rr :=
  ⟨fun _ a _ i _ j => h.source _ (v a) _ i _ (u j),
    fun _ a _ i _ e _ j => h.site _ (v a) _ i _ (v e) _ j⟩

theorem Interactions.identical (h : Interactions M₀ S A ll) (e : Interactions M₁ S A ll)
    (x : u ∈ labelsOf ll) (y : v ∈ domain S ll) : M₀ u v = M₁ u v := by
  obtain ⟨X,a,d⟩ := label_iff.mp x
  have f := TF.Band.mem d
  rcases mem_union.mp y with t|t
  · exact (h.source _ a _ f _ t).trans (e.source _ a _ f _ t).symm
  obtain ⟨Y,m,n⟩ := label_iff.mp t
  exact (h.site _ a _ f _ m _ n).trans (e.site _ a _ f _ m _ n).symm

end
end FastLDMI.Blocking.Tree
