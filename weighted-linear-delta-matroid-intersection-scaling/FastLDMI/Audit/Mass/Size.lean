import FastLDMI.Audit.Mass.Factors

/-! # Explicit dependence of the numerical width on dimension and weight -/

namespace FastLDMI.Audit.Mass
open History Scaling
noncomputable section
set_option maxHeartbeats 230000

variable {d n W r k a b : ℕ}

theorem fee_bits (d W : ℕ) (h : 0 < d) :
    bits (feeCap d W + 1) ≤ 18 + 3*bits d + bits (W+1) := by
  refine polynomial (Nat.succ_pos _) ?_
  let M := (d+1)^3*(W+1)
  have u : d^3*(W+1) ≤ M :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ d) _)
  have r : d+1 ≤ M :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) (d+1)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos W))
  have z := bits_le h
  unfold feeCap Dual.chargeLimit base quota Driver.Shield.width
  rw [Nat.mul_assoc,Nat.mul_assoc]
  change _ ≤ 2^18 * M
  omega

theorem width_estimate (h : 0 < d) (e : bits d ≤ 17 + b) (W T : ℕ) :
    width d W T ≤ 3*T + 32*(33+b)*(33+b+bits (W+1)) := by
  let a := 33+b
  let l := 33+b+bits (W+1)
  have p : 1 ≤ a := by unfold a;omega
  have v := Nat.le_mul_of_pos_left l p
  have x := coefficient_bits d
  have y := fee_bits d W h
  have s : bits (factor d) + bits (perDigit d) ≤ 5*a := by
    have := factor_bits d
    have := digit_bits d
    unfold a;omega
  have c : History.count d W ≤ 3*l := by unfold l History.count;omega
  have t := Nat.mul_le_mul s c
  rw [Nat.add_mul,Nat.mul_comm (bits (factor d)),
    show 5*a*(3*l) = 15*(a*l) by ring] at t
  unfold width overheadBits growthBits
  rw [show 32*(33+b)*(33+b+bits (W+1)) = 32*(a*l) by
    unfold a l; ring]
  have f : bits (coefficient d) + 2*bits (feeCap d W + 1) ≤ 7*l := by
    unfold l;omega
  omega

theorem public_width (N W T : ℕ) (h : 0 < N) :
    width ((256*421)*N) W T ≤
      3*T + 32*(33+bits N)*(33+bits N+bits (W+1)) := by
  have p := Nat.mul_pos (by decide : 0 < 256*421) h
  refine width_estimate p ?_ _ _
  apply bit_test p
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (by decide) (bits_cover N) (by decide)


end
end FastLDMI.Audit.Mass
