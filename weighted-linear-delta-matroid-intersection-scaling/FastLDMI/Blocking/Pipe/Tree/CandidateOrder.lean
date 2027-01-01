import FastLDMI.Blocking.Pipe.Tree.Owners

/-! The stored reverse indices implement the book order required by terminal flags. -/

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

theorem Group.pos_mem (X : Group N K) (i : Fin X.circuit.width) : X.pos i ∈ X.band.via :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem Group.at_cap (X : Group N K) : X.cap ∈ X.band.full := mem_insert_self ..

theorem Placed.place (a : Placed p b ll) (r : b ≤ N) (m : X ∈ ll) :
    TF.Place X.book (tint ll) (casesOf ll) X.band X.pos := by
  have e := (a.limits _ m).2.trans r
  refine ⟨Group.order e,?_,Group.sep e,?_,?_,?_⟩
  · intro i
    simp [Group.band]
  · change tint ll X.cap = X.site.base
    rw [a.tint_eq r m X.at_cap,Group.vector,Group.unknown]
    rfl
  · intro i
    rw [a.tint_eq r m (TF.Band.mem (X.pos_mem i)),Group.vector,Group.known e]
    rfl
  intro i
  rw [a.cases_eq r m (TF.Band.mem (X.pos_mem i)),Group.chosen,Group.known e]
  rfl

theorem Stock.ready (h : Stock g A B k p z₀ ll)
    (a : Placed p b ll) (r : b ≤ N) : TF.Ready g A (tint ll) (casesOf ll) (bands ll) := by
  intro X m
  obtain ⟨Y,y,rfl⟩ := List.mem_map.mp m
  exact (a.place r y).inlet (h Y y).suits.flag

theorem identify {Y : Bundle N K} (h : Y ∈ bands ll) :
    ∃ X ∈ ll, X.band = Y := List.mem_map.mp h

end
end FastLDMI.Blocking.Tree
