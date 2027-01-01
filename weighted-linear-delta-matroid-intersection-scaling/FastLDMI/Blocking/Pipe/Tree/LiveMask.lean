import FastLDMI.Blocking.Pipe.Tree.Awake

/-! Detection of precisely the cap keys opened by the archive's live labels. -/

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

namespace Drawn
variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  (cert : Drawn g A S ll X u v F l₀ r₀ P i j)
include cert

variable {Z : Table N K} {c₁ : Fin N}

theorem open_cap (h : Y ∈ ll) :
    Y.cap ∈ openKeys F Z S (domain S ll) P (owner ll) (bands ll) ↔
    Y ∈ Tree.idle P ll ∧ ∃ a ∈ Y.band.via, Live F Z S (domain S ll) P a := by
  classical
  have r : Y.band ∈ bands ll := List.mem_map.mpr ⟨_,h,rfl⟩
  have o := cert.owner _ r _ Y.at_cap
  constructor
  · intro e
    obtain ⟨v,n,d⟩ := openings e
    rw [o] at d
    refine ⟨mem_idle.mpr ⟨h,?_⟩,d⟩
    exact disjoint_right.mpr fun i m => cert.idle v n (o.symm ▸ m)
  rintro ⟨m,d⟩
  obtain ⟨w,t,a⟩ := cert.cap m
  simp only [openKeys,mem_filter]
  exact ⟨mem_sdiff.mpr ⟨t,a⟩,by rw [w];exact d⟩

theorem hit_iff (h : Y ∈ Tree.idle P ll) (y : c₁ ∈ Y.band.via)
    (e : R = Active.survivors F Z S (domain S ll) P
      (domain (S \ P) (Tree.idle P ll)) \ (S \ P)) :
    c₁ ∈ R ↔ Live F Z S (domain S ll) P c₁ := by
  rw [e,mem_sdiff,Active.survived]
  have h₀ : c₁ ∈ domain (S \ P) (Tree.idle P ll) :=
    mem_union_right _ (label_iff.mpr ⟨_,h,y⟩)
  have d : c₁ ∉ S := (mem_sdiff.mp (cert.idle_support h y)).2
  simp [h₀,d]

end Drawn

end
end FastLDMI.Blocking.Tree
