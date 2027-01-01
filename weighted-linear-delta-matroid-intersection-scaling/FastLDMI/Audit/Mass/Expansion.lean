import FastLDMI.Audit.Mass.Term
import FastLDMI.Audit.Mass.Variation

/-! # Per-digit factors, measured in input dimensions -/

namespace FastLDMI.Audit.Mass
open History
noncomputable section
set_option maxHeartbeats 220000

variable {d n W r T a : ℕ}

def perDigit (d : ℕ) := d*factor d + extra d (coefficient d) + 1

theorem one_digit (d : ℕ) : 1 ≤ perDigit d := Nat.succ_pos _

theorem charges_grow (s : n ≤ d) (p : 1 ≤ r) :
    extra n (coefficient d * r) ≤ extra d (coefficient d) * r := by
  unfold extra
  rw [Nat.mul_assoc (32*(d+1)^3),Nat.add_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right s _) _))
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right 8 p) _)

theorem page_initial (s : n ≤ d) (p : a ≤ d * amount n W r) :
    let R := r + feeCap n W + 1
    a + extra n (coefficient d * R) + (feeCap n W+1) ≤ perDigit d * R := by
  let R := r + feeCap n W + 1
  have q : amount n W r ≤ factor d * R := by
    have h := once n W r 0
    simp only [Nat.add_zero] at h
    have p₀ : amount n W r ≤ factor n * (r + feeCap n W + 1) := by omega
    have f : factor n ≤ factor d := by unfold factor;omega
    exact p₀.trans (Nat.mul_le_mul_right _ f)
  have t := p.trans (Nat.mul_le_mul_left d q)
  rw [←Nat.mul_assoc] at t
  have u := charges_grow s (show 1 ≤ R from Nat.succ_pos _)
  dsimp only
  unfold perDigit
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add t u) (by omega)

theorem one_page_bound {a y e b k : ℕ}
    (z : y + e + k ≤ 8^T*(a+k)) (u : a+k+(b+1) ≤ perDigit d * r) :
    y + e + b + 1 ≤ 8^T * perDigit d * r := by
  have g := add_moved z (Nat.one_le_pow _ _ (by decide)) (le_refl (b+1))
  rw [Nat.mul_assoc]
  exact (by omega : y+e+b+1 ≤ y+e+k+(b+1)).trans
    (g.trans (Nat.mul_le_mul_left _ u))


end
end FastLDMI.Audit.Mass
