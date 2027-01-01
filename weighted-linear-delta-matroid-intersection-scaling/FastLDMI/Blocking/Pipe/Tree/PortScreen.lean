import FastLDMI.Blocking.Pipe.Tree.Earlier

/-! Every nonzero hidden edge comes from an earlier active band. -/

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

theorem screen (e : Interactions (sheetRaw s z₀) S A ll) (a : u ∈ S) :
    TF.Screen A (A u) (tint ll) (bands ll) (socket (sheetRaw s z₀) S u) := by
  constructor
  · intro J Z L h i m
    obtain ⟨X,v,rfl⟩ := identify (mem_front h)
    rw [cert.placed.tint_eq cert.le v m]
    exact e.source _ v _ m _ a
  · intro J Z L h i m W y j t
    obtain ⟨X,v,rfl⟩ := identify (mem_front h)
    obtain ⟨Y,w,rfl⟩ := identify (mem_earlier h y)
    have f := cert.placed.aligned cert.le
    rw [h] at f
    have d := cert.placed.lt cert.le w v (f.split.2.2 _ y _ (.head _))
    rw [socket]
    simp only [hide,if_neg (cert.low w (TF.Band.mem t)),e.site _ v _ m _ w _ t,
      if_pos d,cert.placed.tint_eq cert.le v m]
    rfl
  intro J Z L h i m j t
  obtain ⟨X,v,rfl⟩ := identify (mem_front h)
  change hide S (sheetRaw s z₀ i) j ≠ 0 at t
  rw [hide] at t
  split at t
  · contradiction
  next n =>
    have u : j ∈ domain S ll := by_contra fun a => t (cert.sparse v m a z₀)
    obtain ⟨Y,w,y⟩ := label_iff.mp ((mem_union.mp u).resolve_left n)
    rw [e.site _ v _ m _ w _ y] at t
    split at t
    · next d => exact ⟨_,cert.placed.earlier cert.le h v w d,y⟩
    contradiction

end Scene

end
end FastLDMI.Blocking.Tree
