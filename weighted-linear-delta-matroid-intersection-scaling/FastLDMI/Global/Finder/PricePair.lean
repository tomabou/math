import FastLDMI.Global.Finder.RequestFlow
import FastLDMI.Global.Finder.Board

/-! # A single selected child transmits one of its two prices -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {a l : ℤ} {n b γ L : ℕ} {v : Axis V}

variable {u : Record V K} {x : V → K} {y : V}

theorem independent {a' b' : K} (t : s.Success B f {y} x)
    (h₁ : a' * f (s.hub y) + b' * x (s.hub y) = 0)
    (h₂ : a' * f y + b' * x y = 0) : a' = 0 ∧ b' = 0 := by
  refine (t 0 a' b' (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _) ?_).2
  intro j p
  cases j with
  | inl i =>
    have e : i = y := by simpa using p
    subst i
    rw [mulVec_zero]
    exact h₁.symm
  | inr i =>
    have e : i = y := by simpa using p
    subst i
    rw [mulVec_zero]
    exact h₂.symm

theorem crossed (t : s.Success B f {y} x) :
    (f (s.hub y) ≠ 0 ∧ x y ≠ 0) ∨ (f y ≠ 0 ∧ x (s.hub y) ≠ 0) := by
  by_cases a : f (s.hub y) = 0
  · have e := independent t (a':=x y) (b':= -f y)
    have n : f y ≠ 0 := fun b => one_ne_zero (independent t (a':=1) (b':=0)
      (by simp [a]) (by simp [b])).1
    exact .inr ⟨n,fun h => n (neg_eq_zero.mp (e (by simp [a,h]) (by ring)).2)⟩
  have e := independent t (a':=x (s.hub y)) (b':= -f (s.hub y)) (by ring)
  by_cases g : x y = 0
  · exact .inr ⟨fun r => a (neg_eq_zero.mp (e (by simp [g,r])).2),
      fun r => a (neg_eq_zero.mp (e (by simp [g,r])).2)⟩
  exact .inl ⟨a,g⟩

end Heavy

end
end FastLDMI.Global.Finder
