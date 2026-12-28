import GMP.Near.Micro.Stamp

/-!
# Scalar encodings of short fixed-length sequences

The least significant field has index zero. The bound on the
number of fields and the radix are both explicit.
-/

namespace GMP.Near.Micro

def field (p x i : ℕ) := x/p^i%p

def encode (p : ℕ) (v : ℕ → ℕ) (a : ℕ) :=
  sweep (fun i x => x+p^i*v i) 0 a

variable {p n a x y i : ℕ} {v : ℕ → ℕ}

theorem encode_zero (p : ℕ) (v : ℕ → ℕ) : encode p v 0 = 0 := rfl

theorem encode_succ (p : ℕ) (v : ℕ → ℕ) (n : ℕ) :
    encode p v (n+1) = encode p v n + p^n*v n := rfl

theorem encode_eq {u : ℕ → ℕ} (p : ℕ) (eq : ∀ j < n, u j = v j) :
    encode p u n = encode p v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [encode_succ,encode_succ,ih (fun j hj => eq j (Nat.lt_succ_of_lt hj)),
      eq n (Nat.lt_succ_self n)]

theorem encode_lt (_hp : 0 < p) (fit : ∀ j < n, v j < p) : encode p v n < p^n := by
  induction n with
  | zero => rw [encode_zero,Nat.pow_zero]; decide
  | succ n ih =>
    have low := ih (fun j hj => fit j (Nat.lt_succ_of_lt hj))
    have less := fit n (Nat.lt_succ_self n)
    rw [encode_succ,Nat.pow_succ]
    refine (Nat.add_lt_add_right low _).trans_le ?_
    rw [Nat.add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ less

theorem field_low (hp : 0 < p) (lt : i < n) (x y : ℕ) :
    field p (x+p^n*y) i = field p x i := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le lt
  change n = i+1+k at eq
  rw [field,field,eq,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (pow_pos hp i)]
  rw [Nat.add_mul_mod_self_left]

theorem field_high (hp : 0 < p) (low : x < p^i) (fit : y < p) :
    field p (x+p^i*y) i = y := by
  rw [field,Nat.add_mul_div_left _ _ (pow_pos hp i),Nat.div_eq_of_lt low,
    Nat.zero_add,Nat.mod_eq_of_lt fit]

theorem field_encode (hp : 0 < p) (fit : ∀ j < n, v j < p) (lt : i < n) :
    field p (encode p v n) i = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have init := fun j hj => fit j (Nat.lt_succ_of_lt (show j < n from hj))
    rw [encode_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|small
    · subst i
      exact field_high hp (encode_lt hp init) (fit n (Nat.lt_succ_self n))
    rw [field_low hp small]
    exact ih init small

theorem encode_eq_of_field (hp : 0 < p) (low : x < p^n) :
    encode p (field p x) n = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at low
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)).symm
  | succ n ih =>
    have pos := pow_pos hp n
    have lo := Nat.mod_lt x pos
    have equal : encode p (field p x) n = encode p (field p (x%p^n)) n := by
      apply encode_eq
      intro j hj
      simpa only [Nat.mod_add_div] using field_low hp hj (x%p^n) (x/p^n)
    have hi : x/p^n < p := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm,← Nat.pow_succ]
      exact low
    rw [encode_succ,equal,ih lo,field,Nat.mod_eq_of_lt hi,Nat.mod_add_div]

end GMP.Near.Micro
