import NR15.Tenure.Pulse

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tenure

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p d D i j k l s e a h R b u n : ℕ} {c : Mem ℕ}




theorem refreshed (h : latest p c d ≤ i) (q : 0 < p) (w : u ≤ p^i) :
    Fresh p d (revise d 0 1 (revise d i u c)) := by
  intro k g
  rw [revised g,ite_eq_right (Nat.not_lt_zero _),revised g]
  split
  · have := Nat.pow_pos q (n:=k);omega
  next ke =>
    have a := alive (h.trans (le_of_not_gt ke)) g
    have b := w.trans (Nat.pow_le_pow_right q (le_of_not_gt ke))
    omega

theorem paid_both (j₀ : latest p c d = j) (q : 0 < p) (g : 1 ≤ s)
    (a : j ≤ i) (l : i ≤ j+D)
    (z : u = 0 ∨ (u ≤ p^i ∧ R*(s*s)*p^j ≤ b)) :
    Spent R s p d D (p^j) b c (revise d 0 1 (revise d i u c)) := by
  have r := duration (u:=u+1) g q l (R:=R) (b:=b) (by
    rcases z with a|⟨a,e⟩
    · left;omega
    · right;exact ⟨by omega,e⟩)
  have v := deposit (j₀.le.trans a) u
  rw [j₀] at v
  have w := Nat.mul_le_mul_left p (value_le 0 d 1 (revise d i u c))
  rw [mul_add,← mul_assoc] at w
  have step : p^j + p * pool d (revise d 0 1 (revise d i u c)) ≤
      p * pool d c + 1 + p*d*(u+1) := by rw [mul_add (p*d)];omega
  have m := Nat.mul_le_mul_left (R*R*s) step
  rw [mul_add,mul_add _ _ (p*d*(u+1)),mul_add _ _ 1,mul_one,
      mul_left_comm (R*R*s) (p*d)] at m
  have f := Nat.mul_le_mul_left (p*d) r
  rw [← mul_assoc (p*d) (1+p^D)] at f
  unfold Spent saved allowance
  rw [add_mul]
  omega


end NR15.Tenure
