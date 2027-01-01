import UFacBounds
import UElimBounds

/-! # Instruction bounds for rank improvement and coordinate compression

One successful pass rebuilds the shared arrays, tests at most one
network per matrix entry, and adds a displacement. There is at most
one more pass than the rank. Compression recomputes at most three
ranks per coordinate and tabulates the resulting address and label
arrays. One final elimination supplies the minor.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

def shortFee (N : ℕ) := 65536 * (N+1)^4

/-- Charge the scalar work by the number of coordinate tests and
the maximum possible number of rank increases plus one. -/
def rankFee (N n p S : ℕ) := 65536 * (N+1)^4 + n*p*(min n p+1)*S

namespace Raise
variable {N i j k : ℕ}

def addFee (N : ℕ) := N * 18 + 2
theorem add_cost (hi : i ≤ N) : i*18+2 ≤ addFee N :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _

def scanFee (n p S : ℕ) := n*p*(S+12)+2

def passFee (N n p S : ℕ) :=
  evalFee N + (elimFee N + (entryFee N + scanFee n p S))

def roundFee (N n p S : ℕ) := 4 + (passFee N n p S + addFee N)

theorem total_cost (hj : j ≤ N) (hk : k ≤ N) (S : ℕ) :
    factorFee N + (min j k+1) * roundFee N j k S ≤ rankFee N j k S := by
  have cut : roundFee N j k S = roundFee N j k 0 + j*k*S := by
    unfold roundFee passFee scanFee
    ring
  rw [cut,Nat.mul_add,← Nat.add_assoc,rankFee]
  apply Nat.add_le_add
  · have hn : min j k + 1 ≤ N + 1 := Nat.succ_le_succ ((min_le_left _ _).trans hj)
    have cost : roundFee N j k 0 ≤ roundFee N N N 0 := by
      unfold roundFee passFee scanFee
      gcongr
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul hn cost) _)
    unfold roundFee passFee scanFee addFee factorFee elimFee entryFee evalFee
    ring_nf
    omega
  · exact le_of_eq (by ring)

end Raise

namespace Shrink
variable {N m : ℕ}

def testFee (N : ℕ) := evalFee N + elimFee N
def coordFee (N : ℕ) := 3 * (testFee N + 4 + 12) + 2
def tableFee (N : ℕ) := N * (0 + 12) + 2
def updateFee (N : ℕ) := 4 + (coordFee N + tableFee N)

theorem table_cost (h : m ≤ N) : m * (0 + 12) + 2 ≤ tableFee N :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem total_cost (h : m ≤ N) :
    m * updateFee N + testFee N ≤ shortFee N := by
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  unfold updateFee tableFee coordFee testFee evalFee elimFee shortFee
  ring_nf
  omega

end Shrink
end SymbolicRank.Uniform
