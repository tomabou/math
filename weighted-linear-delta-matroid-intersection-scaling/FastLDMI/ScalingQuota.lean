import FastLDMI.ScalingDigits

/-!
# How many observation intervals suffice?

A dyadic potential decreases strictly when a nonzero count falls by a
fraction 1/d. It pays both the 63/64 terminal threshold and the 15/16
tree threshold. Additional binary boundaries are counted separately.
-/

namespace FastLDMI.Scaling

namespace Quota

def fuel (d n : Nat) := d * n.log2 + d*n / 2^n.log2 + 1 - d

@[simp] theorem fuel_zero {d : Nat} (hd : 0 < d) : fuel d 0 = 0 := by
  simp only [fuel, Nat.log2_zero, Nat.mul_zero, Nat.pow_zero,Nat.div_one]
  omega

theorem fuel_low (d : Nat) {n : Nat} (hn : 0 < n) : d*n.log2 < fuel d n := by
  have e : d ≤ d*n / 2^n.log2 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
    exact Nat.mul_le_mul_left d (Nat.log2_self_le (by omega))
  unfold fuel
  omega

theorem fuel_high {d : Nat} (hd : 0 < d) (n : Nat) : fuel d n ≤ d * bits n := by
  have e : d*n / 2^n.log2 < d*2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
    rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self hd
  unfold fuel bits
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem log_mono {n m : Nat} (e : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases h : m = 0
  · simp [h]
  · exact (Nat.le_log2 (show n ≠ 0 by omega)).mpr
      (Nat.le_trans (Nat.log2_self_le h) e)

theorem fuel_drop {d n m : Nat} (hd : 0 < d) (h : m.log2 < n.log2) :
    fuel d m < fuel d n := by
  have e : n ≠ 0 := by rintro rfl; simp at h
  have f := fuel_low d (by omega : 0 < n)
  have g := fuel_high hd m
  have a := Nat.mul_le_mul_left d (show bits m ≤ n.log2 from h)
  omega

theorem fuel_mono {d n m : Nat} (hd : 0 < d) (e : m ≤ n) :
    fuel d m ≤ fuel d n := by
  rcases Nat.lt_or_eq_of_le (log_mono e) with h | h
  · exact Nat.le_of_lt (fuel_drop hd h)
  · have a := Nat.div_le_div_right (Nat.mul_le_mul_left d e) (c:=2^n.log2)
    unfold fuel
    rw [h]
    omega

theorem fuel_strict {d n m : Nat} (hd : 0 < d) (hn : 0 < n)
    (e : d * m + n ≤ d * n) : fuel d m < fuel d n := by
  have le : m ≤ n := Nat.le_of_mul_le_mul_left (by omega : d*m ≤ d*n) hd
  rcases Nat.lt_or_eq_of_le (log_mono le) with h | h
  · exact fuel_drop hd h
  · by_cases z : m = 0
    · subst m
      rw [fuel_zero hd]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (fuel_low d hn)
    have a := Nat.log2_self_le (by omega : n ≠ 0)
    have g := Nat.div_le_div_right
      (by omega : d*m + 2^n.log2 ≤ d*n) (c:=2^n.log2)
    rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2))] at g
    have f := fuel_low d (show 0 < m by omega)
    unfold fuel at f ⊢
    rw [h] at f ⊢
    omega

/-- At one boundary, one counter pays. Other counters never increase.
The isolated crossing operation may use a separate interval. -/
inductive Partition : Nat → Nat → Nat → Nat → Prop where
  | done (t v r q : Nat) (len : q ≤ 2) : Partition t v r q
  | cut {t v r t' v' r' q : Nat} (k : Nat) (localCount : k ≤ 2)
      (terminal : t' ≤ t) (tree : v' ≤ v) (bucket : r' ≤ r)
      (progress : (0 < t ∧ 64*t' ≤ 63*t) ∨ (0 < v ∧ 16*v' ≤ 15*v) ∨ r' < r)
      (tail : Partition t' v' r' q) : Partition t v r (k+q)

theorem Partition.bounds {t v r q : Nat} (p : Partition t v r q) :
    q ≤ 2 * (fuel 64 t + fuel 16 v + r + 1) := by
  induction p with
  | done _ _ _ _ len => omega
  | @cut t v r t' v' r' q k localCount ht hv hr more _ ih =>
    have a := fuel_mono (d:=64) (by decide) ht
    have b := fuel_mono (d:=16) (by decide) hv
    rcases more with ⟨pos,h⟩ | ⟨pos,h⟩ | h
    · have := fuel_strict (by decide : 0 < 64) pos (by omega : 64*t' + t ≤ 64*t)
      omega
    · have := fuel_strict (by decide : 0 < 16) pos (by omega : 16*v' + v ≤ 16*v)
      omega
    · omega

theorem Partition.quota_le {t v r q n : Nat} (p : Partition t v r q) (hn : 0 < n)
    (ht : t ≤ n) (hv : v ≤ 2*n) (hr : r ≤ bits n) : q ≤ quota n := by
  have a := p.bounds
  have b := fuel_high (by decide : 0 < 64) t
  have c := fuel_high (by decide : 0 < 16) v
  have d := log_mono ht
  have e := log_mono hv
  rw [Nat.log2_two_mul (by omega : n ≠ 0)] at e
  unfold quota
  unfold bits at *
  omega

end Quota
end FastLDMI.Scaling
