import FastLDMI.Execution.Control.Divider

/-! The optional doubling routine computes the unique Euclidean pair. Its operation count is logarithmic in the numerator including the empty case. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

namespace Index

theorem digit_value {x d q r : ℕ} (p : 0 < d) (h : r + (d+d)*q = x)
    (u : r < d+d) : (digit d q r).value = (x/d,x%d) := by
  rw [Nat.add_mul] at h
  unfold digit
  split
  · have t : x/d = q+q ∧ x%d = r := (Nat.div_mod_unique p).mpr ⟨by rw [Nat.mul_add];omega,
      by assumption⟩
    exact Prod.ext t.1.symm t.2.symm
  · have t : x/d = q+q+1 ∧ x%d = r-d :=
      (Nat.div_mod_unique p).mpr ⟨by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];omega,by omega⟩
    exact Prod.ext t.1.symm t.2.symm

theorem divide_value (x d : ℕ) : (divide x d).value = (x/d,x%d) := by
  induction d using divide.induct x with
  | case1 d h ih =>
    rw [divide,dif_pos h]
    simp only [combine,ih]
    exact digit_value h.1 (Nat.mod_add_div x (d+d)) (Nat.mod_lt _ (by omega))
  | case2 d h =>
    rw [divide,dif_neg h]
    by_cases z : d = 0
    · simp [stop,z]
    have a : x < d := by omega
    rw [Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a];rfl

theorem divide_depth (h : x < d*2^t) : (divide x d).record.length ≤ 8+20*t := by
  induction t generalizing d with
  | zero =>
    have a : x < d := by simpa using h
    rw [divide,dif_neg (by omega)]
    exact le_rfl
  | succ t ih =>
    rw [divide]
    split
    next u =>
      have e : x < (d+d)*2^t := by
        rw [pow_succ',← Nat.mul_assoc, Nat.mul_two] at h
        exact h
      exact (combine_cost _ _ _).trans (by have := ih e;omega)
    · exact le_trans (show (stop x d).record.length ≤ 8 from le_rfl) (Nat.le_add_right _ _)

theorem divide_cost (x d : ℕ) : (divide x d).record.length ≤ 8+20*(x.log2+1) := by
  by_cases a : 0 < d
  · apply divide_depth
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le (Nat.le_mul_of_pos_left _ a)
  rw [divide,dif_neg (by omega)]
  exact le_trans (show (stop x d).record.length ≤ 8 from le_rfl) (Nat.le_add_right _ _)

end Index

end FastLDMI.Steps.Arithmetic
