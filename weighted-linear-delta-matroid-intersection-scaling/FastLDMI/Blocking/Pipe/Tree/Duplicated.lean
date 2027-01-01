import FastLDMI.Blocking.Pipe.Tree.Distant

/-! A discarded duplicate row has zero residual contact with every column. -/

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

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

theorem idle_subset (S P : Finset (Fin N)) (ll : List (Group N K)) :
    domain (S \ P) (idle P ll) ⊆ domain S ll \ P := by
  intro i m
  rcases mem_union.mp m with e|e
  · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩
  obtain ⟨X,a,h⟩ := label_iff.mp e
  obtain ⟨x,y⟩ := mem_idle.mp a
  exact mem_sdiff.mpr ⟨mem_union_right _ (label_iff.mpr ⟨_,x,h⟩),disjoint_right.mp y h⟩

variable {Z : Table N K} {a : Fin N}

theorem Drawn.duplicate (d : Drawn g A S ll X u v F l₀ r₀ P i j) (e : Route.Dual F S P l₀ r₀ Z)
    (l : Live F Z S (domain S ll) P a) (h : a ∉ domain (S \ P) (idle P ll))
    (w : Fin N) : Z a ⬝ᵥ F w = 0 := by
  rcases mem_union.mp l.mem with m|m
  · exact (h (mem_union_left _ (mem_sdiff.mpr ⟨m,l.unused⟩))).elim
  obtain ⟨Y,y,a₀⟩ := label_iff.mp m
  have c : ¬Disjoint P Y.band.via :=
    fun n => h (mem_union_right _ (label_iff.mpr ⟨Y,mem_idle.mpr ⟨y,n⟩,a₀⟩))
  obtain ⟨r,t,x⟩ := not_disjoint_iff.mp c
  have q := d.same _ (List.mem_map.mpr ⟨_,y,rfl⟩) _ x _ a₀
  rw [e.duplicate d.best.2.1 t l.unused q,diff_dot,q.2.2 w,sub_self]

end
end FastLDMI.Blocking.Tree
