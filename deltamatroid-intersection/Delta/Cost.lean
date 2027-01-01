module

public import Delta.Aggregate

/-! Assembly of all charges. No cost at this level is part of the
execution semantics. These expressions are upper bounds on that execution. -/
@[expose] public section

namespace Delta
noncomputable section

variable {n L k t h : ℕ}

theorem charge_bound (r : Rate) (hn : 0 < n) (hl : n ≤ L) (hk : 0 < k) :
    charge r (width n) (k*width n) n L ≤
      1200000000000000 * k * r.price * n * L * (logs L)^32 := by
  let t := width n
  let H := logs L
  let P := r.price*n*L
  let Z := k*P*H^32
  have hh : 0 < H := Nat.succ_pos _
  have ht : t ≤ H := (Nat.le_succ _).trans (log_bounds hl).1
  have h₁ : n*n ≤ P := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ r.pos) hl
  have h₂ : L ≤ P := Nat.le_mul_of_pos_left _ (Nat.mul_pos r.pos hn)
  have h₃ : P ≤ k*P := Nat.le_mul_of_pos_left _ hk
  have h₄ : k*P ≤ Z := Nat.le_mul_of_pos_right _ (Nat.pow_pos hh)
  have h₅ : L ≤ Z := h₂.trans (h₃.trans h₄)
  have h₆ : n ≤ Z := hl.trans h₅
  have h₇ : 1 ≤ Z := hn.trans_le h₆
  have pp : Seed.prep (2^t) t ≤ 4000*Z := by
    have h := prep_bound hn (width_bounds hn).2 (log_bounds hl).1
    rw [mul_assoc 4000 n n,mul_assoc 4000] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (h₁.trans h₃) (Nat.pow_le_pow_right hh (by decide))))
  have run : k*t*coded r t (32*L) n ≤ 231000000000000*Z := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left k ht) (coded_bound r hn hl)).trans ?_
    change k*H*(231000000000000*P*H^31) ≤ 231000000000000*(k*P*H^32)
    exact le_of_eq (by ring)
  have simple : k*t*(n*t) ≤ Z := by
    calc
      _ = k*n*t^2 := by ring
      _ ≤ k*P*H^32 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (hl.trans h₂))
        ((Nat.pow_le_pow_left ht 2).trans (Nat.pow_le_pow_right hh (by decide)))
  have output : (10*n+8)*(k*t*t) ≤ 18*Z := by
    have he : 10*n+8 ≤ 18*n := by omega
    linarith only [Nat.mul_le_mul_right (k*t*t) he,simple]
  have hbudget : budget r (2^t) t (k*t) n L ≤ 1155000000020000*Z := by
    unfold budget
    omega
  calc
    _ ≤ 1200000000000000*Z := by
      change charge r t (k*t) n L ≤ _
      unfold charge
      omega
    _ = _ := by unfold Z P H; ring

end
end Delta
