import FastLDMI.Blocking.Pipe.Tree.NeedleNull

/-! Compaction and extension of kernel vectors by an explicit selector. -/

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

namespace Needle
variable {f : Fin k → Fin N} {Y Z : Sq K k} {a₀ b₀ : Fin k → K} {p₀ : Fin N → K}

open MM.Schur (selector core mul_selector)
variable {w : Flags N}

theorem selected_mem (e : MM.Schur.Chosen w f) (i : Fin k) : f i ∈ mask w :=
  (e.range _).mpr ⟨i,rfl⟩

theorem lift_local (e : MM.Schur.Chosen w f) (a : Fin k → K) (i : Fin k) :
    (selector K f *ᵥ a) (f i) = a i := by
  simp [Matrix.mulVec,dotProduct,selector,e.injective.eq_iff]

theorem lift_supp (e : MM.Schur.Chosen w f) (a : Fin k → K) :
    Supp (mask w) (selector K f *ᵥ a) := by
  intro i n
  have h : ∀ j, i ≠ f j := fun j k => n (k.symm ▸ selected_mem e j)
  simp [Matrix.mulVec,dotProduct,selector,h]

theorem lift_exact (e : MM.Schur.Chosen w f) (u : Supp (mask w) p₀) :
    selector K f *ᵥ (p₀ ∘ f) = p₀ := by
  funext i
  by_cases h : i ∈ mask w
  · obtain ⟨j,rfl⟩ := (e.range _).mp h
    exact lift_local e _ _
  rw [lift_supp e _ _ h,u i h]

theorem lift_dot (p : Fin N → K) (f : Fin k → Fin N) (a : Fin k → K) :
    p ⬝ᵥ selector K f *ᵥ a = (p ∘ f) ⬝ᵥ a := by
  rw [Matrix.dotProduct_mulVec]
  simp [Matrix.vecMul,selector,dotProduct]

theorem lift_map (A : Sq K N) (f : Fin k → Fin N) (a : Fin k → K) (i : Fin k) :
    mv A (selector K f *ᵥ a) (f i) = (core A f *ᵥ a) i := by
  change (A *ᵥ selector K f *ᵥ a) _ = _
  rw [Matrix.mulVec_mulVec,mul_selector]
  rfl

end Needle

end
end FastLDMI.Blocking.Tree
