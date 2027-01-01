import FastLDMI.ScalingMark

/-!
# Signed binary prefixes without bit operations

Each input coordinate is represented by a prefix and a residue. The current
place value is a positive power of two, common to the table. Halving this place
value, comparing it with a residue and subtracting suffice to produce the next
digit. Powers, logarithms and products by a prefix occur only in specifications.
-/

namespace FastLDMI.Scaling

abbrev Digit := Int × Int

def signDigit (a d : Int) : Digit := if decide (a < 0) then (-1, a + d) else (0, a)

def refineDigit (d : Int) (p : Digit) : Digit :=
  if decide (p.2 < d) then (p.1 + p.1, p.2) else (p.1 + p.1 + 1, p.2 - d)

def Fits (a d : Int) : Prop := -d ≤ a ∧ a < d

def Represents (a d : Int) (p : Digit) : Prop := 0 ≤ p.2 ∧ p.2 < d ∧ a = d * p.1 + p.2

theorem signDigits (a d : Int) :
    (signDigit a d).1 = -1 ∨ (signDigit a d).1 = 0 := by
  unfold signDigit
  split <;> simp

theorem sign_correct {a d : Int} (h : Fits a d) : Represents a d (signDigit a d) := by
  unfold Fits at h
  simp only [signDigit, Represents, decide_eq_true_eq]
  split <;> simp <;> omega

theorem refined (d : Int) (p : Digit) :
    (refineDigit d p).1 = 2 * p.1 ∨ (refineDigit d p).1 = 2 * p.1 + 1 := by
  simp only [refineDigit, decide_eq_true_eq]
  split <;> simp only <;> omega

theorem Represents.refine {a d : Int} {p : Digit} (h : Represents a (d + d) p) :
    Represents a d (refineDigit d p) := by
  unfold Represents at *
  rw [Int.add_mul] at h
  simp only [refineDigit, decide_eq_true_eq]
  split <;> simp only [Int.mul_add, Int.mul_one] <;> omega

theorem Represents.last {a : Int} {p : Digit} (h : Represents a 1 p) :
    p = (a, 0) := by
  simp only [Represents, Int.one_mul] at h
  exact Prod.ext (by simp; omega) (by simp; omega)

/-- Neither the residue nor its signed prefix is being used as a packed
representation of other entries. The prefix has at most the magnitude of the
input and the residue is less than the current place. -/
theorem Represents.sizes {a d : Int} {p : Digit} (h : Represents a d p) :
    p.1.natAbs ≤ a.natAbs ∧ p.2.natAbs < d.natAbs := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hd : 1 ≤ d := by omega
  refine ⟨?_, by omega⟩
  by_cases hn : 0 ≤ p.1
  · have hl := Int.mul_le_mul_of_nonneg_right hd hn
    simp only [Int.one_mul] at hl
    omega
  · have hl := Int.mul_le_mul_of_nonpos_right hd (show p.1 + 1 ≤ 0 by omega)
    simp only [Int.one_mul, Int.mul_add, Int.mul_one] at hl
    omega

/-- Binary length for a nonnegative upper bound. The zero case is harmless. -/
def bits (n : Nat) := n.log2 + 1

/-- The constant allows intervals for geometrical shrinkage of both the
terminal count and the tree count as well as isolated crossing operations. -/
def quota (n : Nat) := 256 * bits n

/-- Includes the completion penalty `1 + ∑ |wᵢ|`. Here `n` bounds both the
public size and the number of pair costs after completion. -/
def sourceBound (n W : Nat) := 1 + n * W

def peak (n W : Nat) := amplify n (quota n) * sourceBound n W

def horizon (n W : Nat) := bits (peak n W)

theorem bits_pos (n : Nat) : 0 < bits n := Nat.succ_pos _

theorem bits_le {n : Nat} (hn : 0 < n) : bits n ≤ 2 * n := by
  have := Nat.log2_le_self n
  unfold bits
  omega

theorem bits_test {n : Nat} (hn : 0 < n) (k : Nat) :
    (2 ^ k : Nat) ≤ n ↔ k < bits n := by
  unfold bits
  rw [← Nat.le_log2 (by omega : n ≠ 0)]
  omega

theorem bits_cover (n : Nat) : n < 2 ^ bits n := Nat.lt_log2_self

theorem peak_small {n W : Nat} (hn : 0 < n) :
    peak n W ≤ 2^14 * n^3 * (W + 1) := by
  have e : base (quota n) + quota n + 1 ≤ 1539 * n := by
    have := bits_le hn
    unfold base quota
    omega
  have a := Nat.mul_le_mul_left (10*n) e
  have b : sourceBound n W ≤ n * (W+1) := by
    unfold sourceBound
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h := Nat.mul_le_mul a b
  unfold peak amplify
  have h' := Nat.mul_le_mul_right (n^3 * (W + 1)) (by decide : 15390 ≤ 2^14)
  grind

theorem horizon_small {n W : Nat} (hn : 0 < n) :
    horizon n W ≤ 14 + 3 * bits n + bits (W + 1) := by
  have upper : peak n W < 2^(14 + 3 * bits n + bits (W + 1)) := by
    apply Nat.lt_of_le_of_lt (peak_small hn)
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm 3, Nat.pow_mul]
    have e := Nat.pow_le_pow_left (Nat.le_of_lt (bits_cover n)) 3
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left (2^14) e))
    exact Nat.mul_lt_mul_of_pos_left (bits_cover _) (Nat.mul_pos
      (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide))))
  by_cases h : peak n W = 0
  · simp only [horizon, bits, h, Nat.log2_zero]
    omega
  · exact (Nat.log2_lt h).mpr upper

theorem amplified_bound {n W : Nat} {c : Int} (h : c.natAbs ≤ sourceBound n W) :
    ((amplify n (quota n) : Int) * c).natAbs ≤ peak n W := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, peak]
  exact Nat.mul_le_mul_left _ h

theorem fits_horizon {n W : Nat} {a : Int} (h : a.natAbs ≤ peak n W) :
    Fits a ((2 ^ horizon n W : Nat) : Int) := by
  have e : peak n W < 2 ^ horizon n W := bits_cover _
  unfold Fits
  omega

end FastLDMI.Scaling
