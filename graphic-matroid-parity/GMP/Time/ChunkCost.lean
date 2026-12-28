import GMP.Time.Collect

/-!
# Scalar bounds for the short-index service

With b the ceiling of one eighth of the logarithmic parameter, the
square of the full preprocessing cost is at most a constant times n.
At most 8d lookups suffice for every polynomially bounded index below
(2n)^d. Thus processing it never presumes unit cost on a long vector.
-/

namespace GMP.Cost.Chunk

def length (n : ℕ) : ℕ := (Nat.clog 2 (2*n) + 7) / 8

theorem build_bound (b : ℕ) : (build b).2 ≤ 88 * 2^(3*b) := by
  have hi : b < 2^b := Nat.lt_two_pow_self
  have hsq := Nat.mul_le_mul (Nat.one_le_two_pow (n := b)) (Nat.one_le_two_pow (n := b))
  have h1 : 8 + 4*b ≤ 12 * 2^b * (2^b * 2^b) := by
    have h : 8 + 4*b ≤ 12 * 2^b := by omega
    exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h2 := Nat.mul_le_mul_right (2^b * 2^b) (show 21 + 55*b ≤ 76 * 2^b by omega)
  rw [build_eq]
  refine (Nat.add_le_add h1 h2).trans_eq ?_
  rw [show 3*b=b+(b+b) by omega,pow_add,pow_add]
  ring

theorem build_square {n : ℕ} (hn : 0 < n) :
    (build (length n)).2 ^ 2 ≤ 991232*n := by
  let w := Nat.clog 2 (2*n)
  let b := length n
  have hw : 2^w.pred < 2*n :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have le : 3*b*2 ≤ w.pred+6 := by
    change 3*((w+7)/8)*2 ≤ w.pred+6
    rw [Nat.pred_eq_sub_one]
    omega
  have small : (2^(3*b))^2 ≤ 2*n*64 := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_right 64 hw.le)
  calc
    _ ≤ (88 * 2^(3*b))^2 := Nat.pow_le_pow_left (build_bound _) 2
    _ = 88^2 * (2^(3*b))^2 := by ring
    _ ≤ 88^2 * (2*n*64) := Nat.mul_le_mul_left _ small
    _ = _ := by ring

theorem enough (n d : ℕ) : (2*n)^d ≤ 2^(8*d*length n) := by
  have h : Nat.clog 2 (2*n) ≤ 8 * length n := by unfold length; omega
  have h' := (Nat.le_pow_clog (by decide : 1 < 2) (2*n)).trans
    (Nat.pow_le_pow_right (by decide) h)
  rw [show 8*d*length n = (8*length n)*d by ring,pow_mul]
  exact Nat.pow_le_pow_left h' _

theorem padded_bound {n : ℕ} (hn : 0 < n) (d : ℕ) :
    2^(8*d*length n) ≤ (512*n)^d := by
  let w := Nat.clog 2 (2*n)
  have hw : 2^w.pred < 2*n :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have le : 8*length n ≤ w.pred+8 := by
    change 8*((w+7)/8) ≤ w.pred+8
    rw [Nat.pred_eq_sub_one]
    omega
  rw [show 8*d*length n = (8*length n)*d by ring,pow_mul]
  apply Nat.pow_le_pow_left
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans ?_
  rw [pow_add]
  exact (Nat.mul_le_mul_right 256 hw.le).trans_eq (by ring)

/-- Actual query cost and semantics for indices in the advertised range.
The highest differing digit is valid without a truncation hypothesis
on the digit index in the conclusion. -/
theorem service {n a m d : ℕ} (hn : 0 < n) (ha : a < (2*n)^d) (hm : m < (2*n)^d) :
    let b := length n
    let k := 8*d
    let t := build b
    let z := query ((t.1,k),a,m)
    let out := z.1.2
    t.2 ^ 2 ≤ 991232*n ∧ z.2 = 1 + 424*d ∧ z.1.1 = t.1 ∧
    out.1 = value (selected a m (k*b)) ∧ out.1 < out.2.1 ∧
    out.2.1 = 2^(selected a m (k*b)).length ∧ out.2.1 ≤ (512*n)^d ∧
    (0 < out.2.2 → bit a (out.2.2-1) ≠ bit m (out.2.2-1)) ∧
    (∀ i, out.2.2 ≤ i → bit a i = bit m i) := by
  dsimp only
  rw [query_eq]
  let b := length n
  let k := 8*d
  have selected' := selected_spec a m (k*b)
  have high := highest_spec a m (k*b)
  have bound := extract_bounds a m (k*b)
  refine ⟨build_square hn,?_,?_,selected'.1,bound.1,selected'.2,
    bound.2.1.trans (padded_bound hn d),high.1,?_⟩
  · dsimp only
    omega
  · rw [build_eq]
    rfl
  · intro i hi
    rcases lt_or_ge i (k*b) with h | h
    · exact high.2 i hi h
    have pad := (enough n d).trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [bit,bit,Nat.div_eq_of_lt (ha.trans_le pad),Nat.div_eq_of_lt (hm.trans_le pad)]

end GMP.Cost.Chunk
