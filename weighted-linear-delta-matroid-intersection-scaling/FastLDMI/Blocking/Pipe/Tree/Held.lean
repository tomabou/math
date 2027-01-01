import FastLDMI.Blocking.Pipe.Tree.Awaken

/-! The retained domain still contains every survivor and no new labels. -/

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

theorem awake_bounds (S R : Finset (Fin N)) (ll : List (Group N K))
    (e : R ⊆ labelsOf ll) :
    S ∪ R ⊆ domain S (awake R ll) ∧ domain S (awake R ll) ⊆ domain S ll := by
  constructor
  · apply union_subset_union Subset.rfl
    intro i h
    obtain ⟨X,x,m⟩ := label_iff.mp (e h)
    exact label_iff.mpr ⟨X,awake_iff.mpr ⟨x,i,m,h⟩,m⟩
  apply union_subset_union Subset.rfl
  intro i h
  obtain ⟨X,m,w⟩ := label_iff.mp h
  exact label_iff.mpr ⟨X,(awake_iff.mp m).1,w⟩

theorem live_bounds (h : T ⊆ domain (S \ P) (idle P ll)) (v : S \ P ⊆ T)
    (e : R = T \ (S \ P)) :
    T ⊆ domain (S \ P) (awake R (idle P ll)) ∧
    domain (S \ P) (awake R (idle P ll)) ⊆ domain (S \ P) (idle P ll) := by
  have r : R ⊆ labelsOf (idle P ll) := by
    rw [e]
    intro i m
    obtain ⟨d,y⟩ := mem_sdiff.mp m
    exact (mem_union.mp (h d)).resolve_left y
  have t := awake_bounds (S \ P) R _ r
  rw [e,union_sdiff_of_subset v] at t
  rwa [e]

end
end FastLDMI.Blocking.Tree
