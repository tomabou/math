import NR53.WedgeRead
import NR53.Front

/-! Auxiliary contact rectangles over the real-pair coordinates.
The vectors serving as column labels are logical witnesses only.
They are never part of an input. The three rectangles together with
the original table represent the form on both bases. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Aux
open NR53 Matrix Finset Skew

abbrev Table (F : Type) := (ℕ × ℕ) × Grid F × Grid F × Grid F

variable {F : Type} [Field F] {n m r : ℕ}
    {C : Matrix (Fin n) (Fin n) F}
    {Z : ℕ → Fin n → F} {π : Table F}

abbrev width (π : Table F) := π.1.1
abbrev height (π : Table F) := π.1.2
abbrev left (π : Table F) := π.2.1
abbrev right (π : Table F) := π.2.2.1
abbrev square (π : Table F) := π.2.2.2

structure Stored (C : Matrix (Fin n) (Fin n) F) (r : ℕ)
    (Z : ℕ → Fin n → F) (π : Table F) : Prop where
  size : height π ≤ width π
  color : ∀ i < width π, ∀ j, Z i j ≠ 0 → (j.val < r ↔ i < height π)
  left : ∀ i < height π, ∀ j : Fin n, Aux.left π i j.val = (Z i ᵥ* C) j
  right : ∀ i : Fin n, i.val < r → ∀ j < width π,
      Aux.right π i.val j = (C *ᵥ Z j) i
  square : ∀ i < height π, ∀ j < width π,
      Aux.square π i j = Z i ⬝ᵥ C *ᵥ Z j

def Supported (π : Table F) (Z : ℕ → Fin n → F) (S : Set (Fin n)) :=
  ∀ i < width π, ∀ j, Z i j ≠ 0 → j ∈ S

def Updated (C' : Matrix (Fin m) (Fin m) F) (r' : ℕ)
    (L : (Fin n → F) →ₗ[F] (Fin m → F))
    (Z : ℕ → Fin n → F) (π ρ : Table F) :=
  ρ.1 = π.1 ∧ Stored C' r' (L ∘ Z) ρ

end NR15.Flag.Aux
