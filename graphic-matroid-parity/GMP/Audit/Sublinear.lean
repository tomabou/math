import GMP.Audit.Search

namespace GMP.Search.Audit

open GMP.Cost GMP.Queries.Digit GMP.Search.Schedule
open GMP.Search.Dials GMP.Search.Geometry GMP.Search.Wire

variable {n m k a b i j : ℕ}

/-! ## Sublinear preparation, including storage and all copies -/

theorem six (hn : 0 < n) : 6*Mini.width (slots n) ≤ Time.width n + 6144 := by
  have e : Mini.width (slots n) = 2^(depth n+depth n) := by
    rw [pow_add,Mini.width,slots]
  by_cases lo : order n < 24
  · have p : depth n = 5 := by unfold depth stride; omega
    rw [e,p]
    omega
  have high : depth n+depth n+5 ≤ order n := by unfold depth stride; omega
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) high
  have c : 2^order n < 4*Time.width n := Amort.power_upper (Time.width_pos hn)
  rw [pow_add _ _ 5,← e] at b
  omega

theorem rows_small (n : ℕ) : slots n^5 ≤ Mini.limit (slots n) := by
  have a : depth n ≤ slots n := Nat.lt_two_pow_self.le
  have b : 5 ≤ slots n := le_trans (by decide) (slots_lb n)
  change (2^depth n)^5 ≤ 2^(slots n*slots n)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul a b)

set_option exponentiation.threshold 6144 in
theorem weight_sq (hn : 0 < n) :
    (Mini.amount (slots n) * slots n ^ 5)^2 ≤ (4*2^6144)*n := by
  let k := slots n
  have z := Nat.mul_le_mul_left (Mini.amount k) (rows_small n)
  refine (Nat.pow_le_pow_left z 2).trans ?_
  change (Mini.amount k * Mini.limit k)^2 ≤ _
  rw [Mini.amount,Mini.limit,← pow_add,← pow_add,← pow_mul]
  have e : (Mini.width k+Mini.width k+Mini.width k)*2 ≤ Time.width n+6144 := by
    have h : 6*Mini.width k ≤ Time.width n+6144 := six hn
    omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans ?_
  rw [pow_add,mul_right_comm]
  exact Nat.mul_le_mul_right _ (Amort.power_upper hn).le


theorem generated (hn : 0 < n) :
    let k := slots n
    let z := Forge.kits k
    Length z.1 + z.2 ≤ 4096*(Mini.amount k * k^5) := by
  dsimp only
  rw [(relations hn).2.2.1,(copies _).2]
  let k := slots n
  have hk : 0 < k := lt_of_lt_of_le (by decide) (slots_lb n)
  have a : 0 < Mini.limit k := Nat.two_pow_pos _
  have b : 0 < Mini.amount k := Nat.mul_pos a a
  have c := Nat.le_mul_of_pos_right (Mini.amount k) (Nat.pow_pos hk (n := 5))
  have d : Mini.width k ≤ Mini.amount k * k^5 :=
    (show Mini.width k ≤ k^5 by
      rw [Mini.width,← pow_two]; exact Nat.pow_le_pow_right hk (by decide)).trans
      (Nat.le_mul_of_pos_left _ b)
  have r := Nat.mul_le_mul_left (Mini.amount k) (Amort.row hk)
  rw [Nat.mul_left_comm] at r
  have p := (Mini.prepare_spec k).2
  unfold Mini.price at p
  change 3*Mini.amount k + (3*(Mini.prepare k).2 + 3) ≤ 4096*(Mini.amount k * k^5)
  omega

set_option exponentiation.threshold 6144 in
/-- An explicit little-o estimate. Every prescribed fixed multiple of
the table storage and generation cost eventually fits within n. -/
theorem sublinear (q : ℕ) :
    ∃ N, ∀ n ≥ N,
      let z := Forge.kits (slots n)
      q*(Length z.1 + z.2) ≤ n := by
  refine ⟨(q*4096)^2*(4*2^6144)+1,?_⟩
  intro n hn
  have pos := Nat.zero_lt_of_lt hn
  dsimp only
  refine (Nat.mul_le_mul_left _ (generated pos)).trans ?_
  rw [← Nat.mul_assoc]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ (weight_sq pos)).trans ?_
  rw [← Nat.mul_assoc, pow_two n]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt hn)

end GMP.Search.Audit
