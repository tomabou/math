import ElimHeight

/-! # Heights of the factors and the Schur complement entries

The height estimate follows the two successive matrix products in the
construction of the shared arrays for every entry.
-/
set_option autoImplicit false
namespace SymbolicRank

def hFactor (N L : ℕ) := 2048 * (N + 1)^7 * (L + 1)
def hEntry (N L : ℕ) := 64 * (N + 1)^2 * (L + 1)
def hEval (N L : ℕ) := 8 * (N + 1) * (L + 1)

namespace Factor
variable {i j N L : ℕ}

theorem eval_height (hi : i ≤ N) :
    L + (1 + i * (L + L + 2)) + 1 ≤ hEval N L := by
  have := Nat.mul_le_mul_right (L + L + 2) hi
  unfold hEval
  ring_nf at *
  omega

theorem elim_height (N L : ℕ) : hElim N L ≤ hFactor N L := by
  unfold hFactor hElim
  ring_nf
  omega

theorem input_height (N L : ℕ) : L + 1 ≤ hFactor N L :=
  (Elim.hElim_min N L).trans (elim_height N L)

theorem factor_height (hj : j ≤ N) :
    1 + j * (hElim N L + L + 2) ≤ hFactor N L := by
  have := Nat.mul_le_mul_right (hElim N L + L + 2) hj
  unfold hFactor hElim at *
  ring_nf at *
  omega

def firstHt (N L : ℕ) := 1 + N * (L + L + 2)
def secondHt (N L : ℕ) := 1 + N * (L + firstHt N L + 2)

theorem first_height (N L : ℕ) : firstHt N L ≤ hEntry N L := by
  unfold firstHt hEntry
  ring_nf
  omega

theorem out_height (N L : ℕ) : L + secondHt N L + 1 ≤ hEntry N L := by
  unfold secondHt firstHt hEntry
  ring_nf
  omega

theorem second_height (N L : ℕ) : secondHt N L ≤ hEntry N L := by
  have := out_height N L
  omega

end Factor
end SymbolicRank
