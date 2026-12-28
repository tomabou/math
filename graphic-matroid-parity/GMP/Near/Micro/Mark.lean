import GMP.Near.Micro.Peak

/-!
# Adding one mark, with no carry across existing marks
-/

namespace GMP.Near.Micro

def mark (m power : ℕ) := if m/power%2 = 0 then m+power else m

variable {m i d n : ℕ}

theorem mark_zero (m : ℕ) : mark m 0 = m := by simp [mark]

theorem high_plus (m d : ℕ) : high (m+2^d) d = high m d+1 := by
  have h := Nat.add_mul_div_left m 1 (two_pos d)
  rw [Nat.mul_one] at h
  exact h

theorem plus_below (m : ℕ) (lt : i < d) : digit (m+2^d) i = digit m i := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le lt
  change d = i+1+k at eq
  have p : 2^d = 2^i*(2*(2^k)) := by rw [eq,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]
  unfold digit high
  rw [p,Nat.add_mul_div_left m _ (two_pos i)]
  omega

theorem plus_above (empty : digit m d = 0) (lt : d < i) :
    digit (m+2^d) i = digit m i := by
  have eq : high (m+2^d) (d+1) = high m (d+1) := by
    rw [next_high,next_high,high_plus]
    unfold digit at empty
    omega
  rw [digit,digit,high_later eq lt]

theorem digit_mark (m d i : ℕ) :
    digit (mark m (2^d)) i = if i = d then 1 else digit m i := by
  change digit (if digit m d = 0 then m+2^d else m) i = _
  by_cases empty : digit m d = 0
  · rw [ite_eq_left empty]
    rcases lt_trichotomy i d with lt|eq|gt
    · exact (plus_below _ lt).trans (ite_eq_right lt.ne).symm
    · subst i
      rw [ite_eq_left rfl,digit,high_plus]
      unfold digit at empty
      omega
    exact (plus_above empty gt).trans (ite_eq_right gt.ne').symm
  rw [ite_eq_right empty]
  split
  next eq =>
    subst i
    have := digit_lt m d
    omega
  rfl

theorem mark_lt (lt : d < n) (h : m < 2^n) : mark m (2^d) < 2^n := by
  change (if digit m d = 0 then m+2^d else m) < _
  split
  next empty =>
    have eq : high (m+2^d) (d+1) = high m (d+1) := by
      rw [next_high,next_high,high_plus]
      unfold digit at empty
      omega
    have zero : high (m+2^d) n = 0 := (high_later eq lt).trans (Nat.div_eq_of_lt h)
    have low : (m+2^d)/2^n < 1 := Nat.lt_one_iff.mpr zero
    simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul (two_pos n)).mp low
  exact h

theorem radix_mark_before (m : ℕ) (le : n ≤ d) :
    radix n (mark m (2^d)) = radix n m := by
  apply congrArg Prod.snd
  apply pack_eq
  · intro j hj
    rw [digit_mark,ite_eq_right (hj.trans_le le).ne]
  exact fun _ _ => rfl

theorem radix_mark (n m d : ℕ) : radix n (mark m (2^d)) ≤ radix n m * 2 := by
  induction n with
  | zero => exact (by decide : 1 ≤ 1*2)
  | succ n ih =>
    rw [radix_succ,radix_succ,digit_mark]
    by_cases eq : n = d
    · rw [ite_eq_left eq,ite_eq_left rfl,radix_mark_before m eq.le]
      split <;> omega
    rw [ite_eq_right eq]
    split <;> omega

end GMP.Near.Micro
