import GMP.Mid.Settled

/-! # Including the seven calls and the scalar routing cost -/

namespace GMP.Panels.Shelf

theorem Invoice.stack {n m k j p e g f : ℕ} {K : ℝ}
    (z : Invoice n m k j K p e g f f) (pos : 0 < f) :
    Invoice n m k j (87*K) p e g (7*f+80) f := by
  have many {x : ℕ} {a : ℝ} (h : (x:ℝ) ≤ K * a) : (x:ℝ) ≤ 87*K*a := by
    rw [mul_assoc]
    have nn := Nat.cast_nonneg (α := ℝ) x
    linarith
  have high : ((7*f+80:ℕ):ℝ) ≤ 87*(f:ℝ) := by
    exact_mod_cast (show 7*f+80 ≤ 87*f by omega)
  have end_ := high.trans (mul_le_mul_of_nonneg_left z.price (by norm_num : (0:ℝ) ≤ 87))
  rw [← mul_assoc,← mul_assoc] at end_
  exact ⟨many z.base,many z.move,many z.entry,end_,
    le_trans (by exact_mod_cast (show f ≤ 7*f+80 by omega)) end_⟩

end GMP.Panels.Shelf
