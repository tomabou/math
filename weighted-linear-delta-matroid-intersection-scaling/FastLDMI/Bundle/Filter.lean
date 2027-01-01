import FastLDMI.Bundle.Direct

/-!
# Joining exposure budgets and equality layers

The proof uses the actual bases of the equality layers. No choice of
transversal in the parent is required.
-/

open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar.Bundle
variable {V I K : Type} (g : V → I) [Field K]

theorem allH {p : H V → Prop} (h : ∀ i j, p (here g i j)) (x : H V) : p x := by
  cases x with
  | inl j => exact h (g j) (.inl ⟨j,rfl⟩)
  | inr j => exact h (g j) (.inr ⟨j,rfl⟩)

theorem at_price (i : I) (q : V → ℤ) :
    atH g i (price q) = price (atV g i q) := by
  ext j; cases j <;> rfl

variable [DecidableEq I]

theorem filtered {P : Family g K} {b q : V → ℤ}
    (h : ∀ i, Respects (price (atV g i q)) (atV g i b) (P i)) :
    Respects (price q) b (direct g P) := by
  intro x
  refine allH g (p := fun t => ∀ ⦃y⦄, direct g P t y ≠ 0 → price q t ≤ b y)
    (fun i j y n => ?_) x
  rw [row,loneV] at n
  split at n
  · rename_i e
    have z := @h i j ⟨y,e⟩ n
    rw [← at_price] at z; exact z
  contradiction

theorem leading (P : Family g K) (b q : V → ℤ) :
    lead (price q) b (direct g P) =
      direct g (fun i => lead (price (atV g i q)) (atV g i b) (P i)) := by
  ext x y
  induction x using allH g
  rename_i i j
  rw [lead_apply,row,row,loneV,loneV]
  by_cases e : g y = i
  · rw [dif_pos e,dif_pos e,lead_apply,← at_price]; rfl
  simp [e]

variable [Fintype V] [Fintype I] [DecidableEq V]

theorem layers {P Q : Family g K} {w : I → ℤ} {q : V → ℤ}
    (p : ∀ i, Plane (P i)) (h : ∀ i, Layer (P i) (atV g i q) (w i) (Q i)) :
    Layer (direct g P) q (∑ i, w i) (direct g Q) := by
  choose X b hx hy using fun i => (h i).point
  refine ⟨⟨direct g X,joinV g b,⟨same p (fun i => (hx i).same),?_,filtered g ?_⟩,?_⟩,
    plane (fun i => (h i).plane)⟩
  · rw [sum g]
    exact sum_congr rfl fun i _ => by rw [atV_joinV,(hx i).sum]
  · intro i; rw [atV_joinV]; exact (hx i).filt
  · rw [leading]
    apply Same.symm
    apply same (fun i => (h i).plane)
    intro i; rw [atV_joinV]; exact (hy i).symm

end FastLDMI.Polar.Bundle
