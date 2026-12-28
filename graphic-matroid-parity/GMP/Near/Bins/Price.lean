import GMP.Near.Bins.Batch

/-!
# Counting the entries and operations of each numerical state

The weight `W` allows the gate to use either a constant number
of operations or a linear scan of comparisons. The former gives
the exponent 98, the latter 99. The spill term is linear in the
number of registrations in either case.
-/

namespace GMP.Near.Bins

def units (b n z : ℕ) := (n+1)*b^80+b*(z/b^20)
def factor (d : ℕ) := 4*d+5+d*(1+d)*d

variable {b d n z W : ℕ}

theorem heads_le (hb : 0 < b) (n z) : n+1 ≤ units b n z :=
  (Nat.le_mul_of_pos_right (n+1) (pow_pos hb 80)).trans (Nat.le_add_right _ _)

theorem scanning_le (hb : 0 < b) (n z) :
    n*b*(b^20+1) ≤ 2*units b n z := by
  have h : n*b*b^20 ≤ units b n z := by
    rw [Nat.mul_assoc,← Nat.pow_succ']
    refine (Nat.mul_le_mul (Nat.le_succ n) (Nat.pow_le_pow_right hb (by decide : 20+1 ≤ 80))).trans
      (Nat.le_add_right _ _)
  have k := (Nat.le_mul_of_pos_right (n*b) (pow_pos hb 20)).trans h
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem slots_le (b : ℕ) (d n z) :
    n*b^80+d*b*(n+z/b^20) ≤ (1+d)*units b n z := by
  have h : b*n ≤ (n+1)*b^80 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_self_pow (by decide) b)
  have k : n*b^80 ≤ units b n z :=
    (Nat.mul_le_mul_right _ (Nat.le_succ n)).trans (Nat.le_add_right _ _)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc d,Nat.mul_add b]
  exact Nat.add_le_add k (Nat.mul_le_mul_left d (Nat.add_le_add_right h _))

theorem reduced_le (hb : 0 < b) (hw : 0 < W) (n z) :
    units b n z ≤ b^17*W*units b n z :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos hb _) hw)

theorem state_le {L P K Y : ℕ} (hb : 0 < b) (hw : 0 < W)
    (cuts : K ≤ d*b) (copies : L ≤ d*b^17) (gate : P+1 ≤ d*W)
    (slots : Y ≤ n*b^80+K*(n+z/b^20)) :
    n*K*(b^20+1)+n+Y+1+L*n+L*Y*(P+1)+1 ≤ factor d*(b^17*W*units b n z) := by
  have a : n*K*(b^20+1) ≤ (2*d)*units b n z := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cuts)).trans ?_
    rw [Nat.mul_left_comm n d,Nat.mul_assoc d,Nat.mul_comm 2 d,Nat.mul_assoc d]
    exact Nat.mul_le_mul_left _ (scanning_le hb n z)
  have c : Y ≤ (1+d)*units b n z :=
    slots.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ cuts) _).trans (slots_le b d n z))
  have e := reduced_le hb hw n z
  have u := heads_le hb n z
  have f : L*n ≤ d*(b^17*W*units b n z) := by
    rw [← Nat.mul_assoc d,← Nat.mul_assoc d]
    exact Nat.mul_le_mul (copies.trans (Nat.le_mul_of_pos_right _ hw)) ((Nat.le_succ n).trans u)
  have g : L*Y*(P+1) ≤ d*(1+d)*d*(b^17*W*units b n z) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul copies c) gate).trans_eq ?_
    ac_rfl
  unfold factor
  rw [Nat.add_mul,Nat.add_mul]
  have i := a.trans (Nat.mul_le_mul_left _ e)
  have j := c.trans (Nat.mul_le_mul_left _ e)
  rw [Nat.mul_assoc 2 d] at i
  rw [Nat.add_mul,Nat.one_mul] at j
  rw [Nat.mul_assoc 4 d]
  omega

end GMP.Near.Bins
