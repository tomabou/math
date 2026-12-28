import GMP.NearCost.Price

/-!
# Counting the row visits of one day

The product of the number of days and the largest daily list fits
the volume estimate already used to cover the auxiliary tour tables.
-/

namespace GMP.NearCost

open GMP.Panels GMP.Queries

def visits (k t : ℕ) := (k+1)*(t+1)^3

theorem row_count (k t : ℕ) : k+1 ≤ visits k t :=
  Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)

theorem write_count (k t : ℕ) : t*(k+1)+1 ≤ visits k t := by
  have first : t*(k+1)+1 ≤ (k+1)*(t+1) := by
    rw [Nat.mul_succ (k+1) t,Nat.mul_comm t]
    omega
  exact first.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))

theorem width_count (k t : ℕ) : Press.width k t true ≤ 4*visits k t := by
  have le : 2*k+1 ≤ 2*(k+1) := by omega
  calc
    _ ≤ (2*t)*(2*(k+1)) := Nat.mul_le_mul_left _ le
    _ = 4*(t*(k+1)) := Nat.mul_mul_mul_comm 2 t 2 (k+1)
    _ ≤ 4*visits k t := Nat.mul_le_mul_left _ (Nat.le_of_lt (write_count k t))

theorem days_count (k t : ℕ) : (t+1)*visits k t ≤ (2*k+1)*(t+2)^140 := by
  rw [visits,Nat.mul_left_comm,← Nat.pow_succ']
  exact Nat.mul_le_mul (by omega)
    ((Nat.pow_le_pow_left (by omega : t+1 ≤ t+2) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))

def weight (n r : ℕ) := (Time.width n+1)^r * Thick.radix n

theorem radix_pos (n : ℕ) : 0 < Thick.radix n := by
  unfold Thick.radix
  exact pow_pos (by decide) _

theorem weight_pos (n r : ℕ) : 0 < weight n r :=
  Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (radix_pos n)

theorem width_le (n : ℕ) {r : ℕ} (h : 1 ≤ r) : Time.width n + 1 ≤ weight n r :=
  (Nat.le_self_pow (Nat.ne_of_gt h) _).trans (Nat.le_mul_of_pos_right _ (radix_pos n))

theorem price_le (n : ℕ) {r d : ℕ} (small : d ≤ r) :
    (Time.width n+2)^d ≤ 2^d * weight n r := by
  have cost : Time.width n+2 ≤ 2*(Time.width n+1) := by omega
  refine (Nat.pow_le_pow_left cost d).trans ?_
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.succ_pos _) small).trans
    (Nat.le_mul_of_pos_right _ (radix_pos n)))

theorem device_le {W E : Type} (F : Thick.Device W E) (n : ℕ) {r : ℕ}
    (small : F.exponent ≤ r) : F.cost n * Thick.radix n ≤ F.coefficient * weight n r := by
  rw [Thick.Device.cost,Thick.price,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (Nat.succ_pos _) small))

end GMP.NearCost
