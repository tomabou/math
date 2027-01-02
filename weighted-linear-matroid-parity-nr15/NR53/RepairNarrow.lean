import NR53.RepairRestore

/-! Elapsed lengths of a positive chain are strict prefix sums. Both the price at entry and the permissible half-open interval for each added coefficient can be read from the old outlet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew

section
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}
variable [Fintype U] {s : I} {d : I → ℤ} {t : U → ℤ} {f : U → I → F} {color : I → Bool}
variable {l : ℕ → ℕ} {b₀ : ℕ}

def elapsedAt (l : ℕ → ℕ) (k : ℕ) : ℤ := ∑ j ∈ range k, (l j:ℤ)
def starts (l : ℕ → ℕ) (k : Fin b₀) := elapsedAt l k.val

theorem elapsedAt_succ (l : ℕ → ℕ) (k : ℕ) :
    elapsedAt l (k+1) = elapsedAt l k + l k := sum_range_succ _ k

theorem elapsedAt_mono (l : ℕ → ℕ) : Monotone (elapsedAt l) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [elapsedAt_succ]
  omega

theorem elapsedAt_nonneg (l : ℕ → ℕ) (k : ℕ) : 0 ≤ elapsedAt l k := by
  simpa [elapsedAt] using elapsedAt_mono l (Nat.zero_le k)

end

/-! The strict upper bound on a stored price difference is essential. Every nonzero is assigned to one half-open time interval and a given axis occurs at most once. -/
section
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a : ℤ}
variable {b : ℕ} {s : I} {d : I → ℤ} {l : ℕ → ℕ} {f : Fin b → I → F}
  {color : I → Bool} {k r : Fin b}

structure Narrow (s : I) (P d : I → ℤ) (l : ℕ → ℕ) (color : I → Bool)
    (f : Fin b → I → F) : Prop extends Records s P d (starts l) color f where
  short : ∀ k i, f k i ≠ 0 → outerPrices s P d (starts l k) i -
      outerPrices s P d (starts l k) s < 2*(l k:ℤ)

variable (v : Narrow s P d l color f)
include v

end

end NR53.Repair
