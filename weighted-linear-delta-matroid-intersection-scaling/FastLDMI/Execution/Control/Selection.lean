import FastLDMI.Execution.Control.Colors

/-! A single quadratic bound covers the full selection interpreter, including side sums, local degrees and all scratch-size reads. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

theorem selection_safe (B : HeapTree t m) (U : Mask t) (M : ℕ) (z : Fin m → ℕ)
    (k : 4*m ≤ b) (l : t ≤ b) (p : 4 ≤ b) (s : m*(t+1) ≤ b)
    (a : M ≤ b) (h : ∀ i, z i ≤ b) : Safe b (Prog.selection t m) (B,U,M,z) := by
  have r : m ≤ b := by omega
  apply Safe.bind (Safe.left.rule Safe.right.fst k l p)
  apply Safe.pair Safe.right
  apply Safe.choose (Safe.lift Safe.left)
    (Safe.candidates (Safe.lift Safe.left) (Safe.lift Safe.right.fst)
      (Safe.lift Safe.right.snd.fst) (Safe.lift Safe.right.snd.snd)
      Safe.right r l (by omega) a h) r s
  intro i
  exact ⟨Safe.score (Safe.lift (Safe.lift Safe.left)) (Safe.lift (Safe.lift Safe.right.fst))
    Safe.left.snd Safe.right r l (by omega),Safe.score_le _ _ _ i⟩

theorem selection_quadratic (B : HeapTree t m) (U : Mask t) (M : ℕ) (z : Fin m → ℕ)
    (k : m ≤ 2*n) (l : t ≤ n) (a : M ≤ 4*n) (h : ∀ i, z i ≤ n) :
    Safe (8*(n+1)^2) (Prog.selection t m) (B,U,M,z) := by
  have w := Nat.mul_le_mul k (Nat.add_le_add_right l 1)
  apply selection_safe
  all_goals first | intro i; have := h i;ring_nf;omega | ring_nf at w ⊢;omega

end FastLDMI.Steps.Arithmetic
