import FastLDMI.Stability.Witness

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}

/-- Self-adjointness refers to the symmetric polar form, in all
characteristics. Its restriction to a single image need not be zero. -/
def Adj (N : Change V K) := ∀ u v, polar u (N *ᵥ v) = polar v (N *ᵥ u)

def Keeps (N : Change V K) (P : Rep V K) := ∀ u, On P u → On P (N *ᵥ u)

structure Arrow (h : V) (N : Change V K) : Prop where
  zero : ∀ v, X h (N *ᵥ v) = 0
  kill : ∀ v, X h v = 0 → N *ᵥ v = 0
  adj : Adj N

theorem Arrow.trivial (h : V) : Arrow h (0 : Change V K) := by
  refine ⟨fun v => ?_,fun v _ => zero_mulVec _,fun u v => ?_⟩
  · rw [zero_mulVec]; rfl
  · rw [zero_mulVec,zero_mulVec,polar0,polar0]

theorem Arrow.square (a : Arrow h N) (u : H V → K) : N *ᵥ N *ᵥ u = 0 :=
  a.kill _ (a.zero u)

/-- Either the operator hits a vector of the plane, or it kills
the plane and its image is in the orthogonal complement. -/
theorem Adj.hits (a : Adj N) (n : N ≠ 0) (p : Plane P)
    (l : Keeps N P) : ∃ u, On P (N *ᵥ u) ∧ N *ᵥ u ≠ 0 := by
  by_cases b : ∀ x, On P x → N *ᵥ x = 0
  · have e : ∃ u, N *ᵥ u ≠ 0 := by
      by_contra s
      apply n
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [zero_mulVec]; by_contra f; exact s ⟨_,f⟩
    obtain ⟨u,k⟩ := e
    refine ⟨u,p.selfdual ?_,k⟩
    intro x s
    rw [a x,b x s,polar0]
  push Not at b
  obtain ⟨x,s,y⟩ := b
  exact ⟨x,l x s,y⟩

end
end FastLDMI.Stability
