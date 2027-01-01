import FastLDMI.Blocking.Pipe.Tree.Residents

/-! A current view of a forecast contains all current sites and sources. -/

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

structure Scene (s : Sheet N) (S : Finset (Fin N)) (ll : List (Group N K))
    (b n : ℕ) (items : List (Record N K)) (p : ℕ) : Prop where
  placed : Placed p b ll
  below : Below p S
  future : b ≤ n
  cap : n ≤ N
  active : View s S ll b items
  manifest : Manifest p ll b n items

namespace Scene
variable (cert : Scene s S ll b n items p)
include cert

theorem le : b ≤ N := cert.future.trans cert.cap

theorem limit (v : X ∈ ll) : X.bound ≤ N := (cert.placed.limits X v).2.trans cert.le

theorem low (v : X ∈ ll) (t : u ∈ X.band.full) : u ∉ S :=
  cert.placed.out cert.le cert.below v t

theorem here (v : X ∈ ll) :
    ∃ d, b ≤ d ∧ ∀ i ∈ X.band.full, s i = (Record.retire X d).slot i := by
  obtain ⟨d,y,h⟩ := cert.manifest.holds X v
  exact ⟨d,y,fun _ m => cert.active.filled _ h _ ((retire_covered (cert.limit v) d).mpr m)⟩

theorem column (v : X ∈ ll) (t : u ∈ X.band.full) :
    (s u).col = ⟨X.query u,X.stamp⟩ := by
  obtain ⟨d,_,h⟩ := cert.here v
  rw [h _ t]
  rcases mem_insert.mp t with e|e
  · rw [show u = X.cap from e,cap_slot (cert.limit v),Group.query,Group.unknown]
    rfl
  rw [retire_slot (cert.limit v) e]

theorem row (v : X ∈ ll) :
    ∃ d, b ≤ d ∧ ∀ i ∈ X.band.via,
      (s i).row = ⟨X.site.pivot,X.stamp,d⟩ ∧ i ∈ available s := by
  obtain ⟨d,y,h⟩ := cert.here v
  refine ⟨d,y,?_⟩
  intro i m
  rw [mem_available,h _ (TF.Band.mem m),retire_slot (cert.limit v) m]
  exact ⟨rfl,rfl⟩

end Scene

end
end FastLDMI.Blocking.Tree
