import GMP.Near.Micro.Index

/-!
# Leading differences over arithmetic ranks

Position zero is the least significant bit. An unequal pair has
a unique highest differing position, independent of the chosen
leading zero padding.
-/

namespace GMP.Near.Micro

def high (x d : ℕ) := x / 2^d
def digit (x d : ℕ) := high x d % 2

def Split (x y d : ℕ) := high x (d+1) = high y (d+1) ∧ high x d ≠ high y d

variable {x y z d t n : ℕ}

theorem two_pos (d : ℕ) : 0 < 2^d := pow_pos (by decide) d

theorem high_zero (x : ℕ) : high x 0 = x := by simp [high]

theorem high_add (x d t : ℕ) : high x (d+t) = high (high x d) t := by
  rw [high,Nat.pow_add,← Nat.div_div_eq_div_mul]
  rfl

theorem next_high (x d : ℕ) : high x (d+1) = high x d/2 := by
  rw [high_add]
  rfl

theorem digit_add (x d t : ℕ) : digit x (d+t) = digit (high x d) t := by
  rw [digit,high_add]
  rfl

theorem digit_lt (x d : ℕ) : digit x d < 2 :=
  Nat.mod_lt _ (by decide)

theorem digit_of_mod (x : ℕ) (lt : d < n) : digit (x%2^n) d = digit x d := by
  have eq := Nat.testBit_mod_two_pow x n d
  simp only [lt,decide_true,Bool.true_and,Nat.testBit_eq_decide_div_mod_eq] at eq
  have test : digit (x%2^n) d = 1 ↔ digit x d = 1 :=
    decide_eq_decide.mp eq
  have := digit_lt (x%2^n) d
  have := digit_lt x d
  omega

theorem digit_below (lt : x < 2^d) : digit x d = 0 := by
  rw [digit,high,Nat.div_eq_of_lt lt]

theorem high_mono (d : ℕ) (le : x ≤ y) : high x d ≤ high y d := Nat.div_le_div_right le

theorem high_later (h : high x d = high y d) (le : d ≤ t) : high x t = high y t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [high_add,high_add,h]

theorem high_lt (h : high x t < high y t) (le : d ≤ t) : high x d < high y d := by
  by_contra! ge
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [high_add,high_add] at h
  exact h.not_ge (high_mono k ge)

theorem high_eq (h : high x (d+1) = high y (d+1)) :
    high x d = high y d ↔ digit x d = digit y d := by
  simp only [next_high] at h
  unfold digit
  omega

theorem Split.digit_ne (h : Split x y d) : digit x d ≠ digit y d :=
  fun eq => h.2 ((high_eq h.1).mpr eq)

theorem Split.order (h : Split x y d) (lt : x < y) :
    digit x d = 0 ∧ digit y d = 1 := by
  have hp := h.1
  rw [next_high,next_high] at hp
  have le := high_mono d lt.le
  have ne := h.2
  unfold digit
  omega

theorem Split.symm (h : Split x y d) : Split y x d := ⟨h.1.symm,h.2.symm⟩

theorem Split.unique (h : Split x y d) (a : Split x y t) : d = t := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact a.2 (high_later h.1 lt)
  exact h.2 (high_later a.1 gt)

theorem Split.exists_of_high (eq : high x n = high y n) (ne : x ≠ y) :
    ∃ d < n, Split x y d := by
  induction n with
  | zero => simp only [high_zero] at eq; exact (ne eq).elim
  | succ n ih =>
    by_cases same : high x n = high y n
    · obtain ⟨d,lt,h⟩ := ih same
      exact ⟨d,Nat.lt_succ_of_lt lt,h⟩
    exact ⟨n,Nat.lt_succ_self _,eq,same⟩

theorem Split.exists (hx : x < 2^n) (hy : y < 2^n) (ne : x ≠ y) :
    ∃ d < n, Split x y d :=
  exists_of_high (show high x n = high y n by rw [high,high,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]) ne

end GMP.Near.Micro
