import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# A polynomial envelope in one nonnegative integer

The exponent absorbs constants. When the argument is the width
of a vertex label this describes a fixed power of the logarithm.
-/

namespace GMP.Structures

def Poly (f : ℕ → ℕ) := ∃ d : ℕ, ∀ w, f w ≤ (w+2)^d

namespace Poly

variable {f g : ℕ → ℕ}

theorem const (b : ℕ) : Poly (fun _ => b) := by
  refine ⟨b,fun w => le_trans (Nat.lt_two_pow_self (n := b)).le ?_⟩
  exact Nat.pow_le_pow_left (by omega) _

theorem arg : Poly (fun w => w) := ⟨1,fun w => by simp⟩

theorem smaller (big : Poly g) (b : ∀ w, f w ≤ g w) : Poly f := by
  obtain ⟨d,h⟩ := big
  exact ⟨d,fun w => (b w).trans (h w)⟩

theorem add (a : Poly f) (b : Poly g) : Poly (fun w => f w + g w) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,k⟩ := b
  refine ⟨max i j + 1,fun w => ?_⟩
  have u := (h w).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have v := (k w).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  rw [Nat.pow_succ,Nat.mul_add,Nat.mul_two]
  dsimp only
  omega

theorem mul (a : Poly f) (b : Poly g) : Poly (fun w => f w * g w) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,k⟩ := b
  exact ⟨i+j,fun w => (Nat.mul_le_mul (h w) (k w)).trans_eq (Nat.pow_add _ _ _).symm⟩

theorem pow (a : Poly f) (d : ℕ) : Poly (fun w => f w ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa only [Nat.pow_succ] using ih.mul a

end Poly
end GMP.Structures
