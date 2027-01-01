import FastLDMI.Blocking.Pipe.Scalar.MinorSelection

/-! The dual tests imply nonsingularity of the selected compact square. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open scoped Matrix
namespace Drive
variable {f : Fin k → Fin N} {mask₀ : Flags N} {σ τ u v : Fin N}
    {S P T : Finset (Fin N)} {A D : Table N K} {a b : Fin N → K}
    {H G : Sq K k} {Y : Rect K N k}

theorem selected_tests (h : Selected f S P σ τ) (w : Fin k → K)
    (r : w ᵥ* square f A a b σ τ = 0) {i : Fin N} (e : i ∈ P) :
    scatter f w ⬝ᵥ target A a b σ τ i = 0 := by
  obtain ⟨j,rfl⟩ := (h.range _).mp e
  rw [scatter_dot]
  exact congrFun r j

theorem selected_zero (h : Selected f S P σ τ) (w : Fin k → K) (g : Works A S P a b)
    (r : w ᵥ* square f A a b σ τ = 0) : w = 0 := by
  have x := selected_tests h w r h.first.1
  have y := selected_tests h w r h.second.1
  rw [target,if_pos rfl] at x
  rw [target,if_neg h.distinct.symm,if_pos rfl] at y
  have z : ∀ j ∈ P \ S, scatter f w ⬝ᵥ A j = 0 := by
    intro j d
    obtain ⟨m,n⟩ := mem_sdiff.mp d
    have e : j ≠ σ := fun y => n (y.symm ▸ h.first.2)
    have v : j ≠ τ := fun y => n (y.symm ▸ h.second.2)
    simpa [target,e,v] using selected_tests h w r m
  funext i
  exact (scatter_at h.injective w i).symm.trans (g.2 _ (scatter_off h w) z x y (f i))

theorem selected_unit (h : Selected f S P σ τ) (g : Works A S P a b) :
    IsUnit (square f A a b σ τ) := by
  rw [←Matrix.vecMul_injective_iff_isUnit]
  intro x y z
  exact sub_eq_zero.mp (selected_zero h (x-y) g
    (by rw [Matrix.sub_vecMul];exact sub_eq_zero.mpr z))

theorem selected_inverse (d : MM.Schur.Good s) (h : Selected f S P σ τ)
    (g : Works A S P a b) :
    (eliminate s (square f A a b σ τ)).value.1 * square f A a b σ τ = 1 := by
  have y := (eliminate_valid d (square f A a b σ τ)).inv.done
  rw [MM.Schur.residual,sub_eq_zero,Matrix.mul_assoc] at y
  apply (selected_unit h g).mul_left_cancel
  rw [Matrix.mul_one]
  exact y.symm

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
