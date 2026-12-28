import GMP.Capped.Adapter

namespace GMP.Quota

set_option exponentiation.threshold 33000 in
/-- Both integer tests and the actual per-table minimum on the family
from Section 15. Odd z gives an odd augmentation length. -/
theorem powers {z : ℕ} (hz : 1 < z) (board : Outer.Board) (h : board.1.1 = z^32) :
    let n := z^32
    let l := z^14
    (Outer.configure n l).1 = (l,z^7,2,false) ∧
    Capped.choose ((Outer.configure n l).1,board) = (z^4,8) ∧
    z^7*l^2 = z^35 ∧ z^4*l^2 = n := by
  have pos : 0 < z := by omega
  have a : ¬ (z^14)^8 ≤ z^32 := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right hz (by decide : 32 < 14*8)).not_ge
  have b : ¬ (z^14)^13 ≤ (z^32)^3 := by
    rw [← pow_mul,← pow_mul]
    exact (Nat.pow_lt_pow_right hz (by decide : 32*3 < 14*13)).not_ge
  have c : (z^14)^2000 ≤ (z^32)^999 := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right pos (by decide : 14*2000 ≤ 32*999)
  have eq : (z^32)^63 = (z^7)^160 * (z^14)^64 := by
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  have r : Policy.rounded (z^32) (z^14) 160 = z^7 := by
    apply Policy.rounded_eq (Nat.pow_le_pow_right pos (by decide))
    intro i
    rw [eq,Nat.mul_le_mul_right_iff (by positivity : 0 < (z^14)^64),
      Nat.pow_le_pow_iff_left (by decide : 160 ≠ 0)]
  have e : (Outer.configure (z^32) (z^14)).1 = (z^14,z^7,2,false) := by
    rw [(Outer.configure_spec (by positivity) (by positivity)).1]
    have floor : 1 ≤ z^7 := Nat.pow_pos pos
    simp only [Outer.params,Policy.limit,ite_eq_right a,ite_eq_right b,ite_eq_left c,r,max_eq_right floor]
  have f : z^4*(z^14)^2 = z^32 := by rw [← pow_mul,← pow_add]
  have d : z^32 / (z^14*z^14) = z^4 := by
    rw [← pow_two,← f,Nat.mul_div_cancel _ (by positivity)]
  refine ⟨e,?_,?_,f⟩
  · rw [e]
    have ne := (Nat.pow_lt_pow_right hz (by decide : 4 < 7)).not_ge
    simp [Capped.choose,h,Cost.branch,Cost.bind,Cost.mul,Cost.div,Cost.le,Cost.eq,
      Cost.ret,d,ne]
  · rw [← pow_mul,← pow_add]

end GMP.Quota

#print axioms GMP.Quota.powers

