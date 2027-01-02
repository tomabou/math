import NR15.Tenure.Deposit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tenure

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p d D i j k l s e a h R b u n : ℕ} {c : Mem ℕ}



def allowance (p d D : ℕ) := 2+p*d*(1+p^D)
def saved (R s p d : ℕ) (c : Mem ℕ) := (R*R*s)*(p*pool d c)
def Spent (R s p d D a b : ℕ) (c c' : Mem ℕ) :=
  R*R*s*a + saved R s p d c' ≤
    saved R s p d c + allowance p d D * (R*R*s + R*b)

theorem allowance_pos (p d D : ℕ) : 1 ≤ allowance p d D :=
  by unfold allowance;omega

theorem stable (R s p d D : ℕ) (b : ℕ) (c : Mem ℕ) :
    Spent R s p d D 1 b c c := by
  have a : R*R*s ≤ allowance p d D * (R*R*s + R*b) :=
    (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (allowance_pos ..))
  unfold Spent;rw [mul_one];omega

theorem duration (g : 1 ≤ s) (q : 0 < p) (l : i ≤ j+D)
    (z : u ≤ 1 ∨ (u ≤ 1 + p^i ∧ R*(s*s)*p^j ≤ b)) :
    R*R*s*u ≤ (1+p^D)*(R*R*s+R*b) := by
  rcases z with z | ⟨z,t⟩
  · exact ((Nat.mul_le_mul_left _ z).trans_eq (mul_one _)).trans
      ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have x : R*R*s*p^j ≤ R*b := by
    calc
      _ ≤ R*R*s*p^j*s := Nat.le_mul_of_pos_right _ g
      _ = R*(R*(s*s)*p^j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ t
  have h := Nat.mul_le_mul_left (R*R*s) (Nat.pow_le_pow_right q l)
  rw [pow_add,← mul_assoc] at h
  have w := Nat.mul_le_mul_right (p^D) x
  have o := Nat.mul_le_mul_left (R*R*s) z
  rw [mul_add,mul_one] at o
  rw [add_mul,one_mul,mul_add,mul_comm (p^D) (R*b)]
  omega

theorem paid (j₀ : latest p c d = j) (q : 0 < p) (g : 1 ≤ s)
    (a : j ≤ i) (l : i ≤ j+D)
    (z : u ≤ 1 ∨ (u ≤ 1+p^i ∧ R*(s*s)*p^j ≤ b)) :
    Spent R s p d D (p^j) b c (revise d i u c) := by
  have r := duration g q l z
  have v := deposit (j₀.le.trans a) u
  rw [j₀] at v
  have m := Nat.mul_le_mul_left (R*R*s) v
  rw [mul_add,mul_add _ _ (p*d*u),mul_add _ _ 1,mul_one,
      mul_left_comm (R*R*s) (p*d)] at m
  have f := Nat.mul_le_mul_left (p*d) r
  rw [← mul_assoc (p*d) (1+p^D)] at f
  unfold Spent saved allowance
  rw [add_mul]
  omega


end NR15.Tenure
