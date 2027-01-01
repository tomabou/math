import FastLDMI.Execution.Control.Counter
import FastLDMI.Numeric.Dynamic.Setup

/-! Explicit cubic bound for every operand and result in parameter setup. The only contribution from the fixed exponent is a coefficient. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dynamic.Margin

def room (n D c : ℕ) := 256 + 2^D*n + 8192*(c+1)*(n+1)^3

theorem parameters_safe {c : ℕ} (p : 0 < n) (d : 0 < D) :
    Safe (room n D c) (setup n D c) n := by
  let b := room n D c
  have k₀ : 256 ≤ b := by unfold b room;omega
  have k₁ : 2*n ≤ b := by unfold b room;ring_nf;omega
  have k₂ : n*n ≤ b := by unfold b room;ring_nf;omega
  have k₃ : c ≤ b := by unfold b room;ring_nf;omega
  have k₄ : 2^D*n ≤ b := by unfold b room;omega
  have k₅ : c*(2*n) ≤ b := by unfold b room;ring_nf;omega
  have k₆ : 256*(8*(c*(2*n)*(2*n))) ≤ b := by unfold b room;ring_nf;omega
  have k₇ : 256*(8*(c*(2*n)*(2*n)))*n ≤ b := by unfold b room;ring_nf;omega
  have nb : n ≤ b := by omega
  have hM := ceiling_safe p le_rfl nb k₂
  have q := ceiling_spec p (le_refl n)
  have pm : 0 < ceiling n n := by
    by_contra! e
    have t := q.1
    rw [Nat.eq_zero_of_le_zero e] at t
    simp at t
    omega
  have qu := ceiling_spec pm q.2.2
  have hu := hM.seq (ceiling_safe pm q.2.2 nb ((Nat.mul_le_mul q.2.2 q.2.2).trans k₂))
  have hu' := qu.2.2.trans q.2.2
  have hr : (counter n n).2 ≤ 2*n := counter_eq.trans_le (Scaling.bits_le p)
  have r := Nat.mul_le_mul_left c hr
  have hR := (literal_safe (x:=n) k₃).times (counter_safe p k₁).snd k₃
    (hr.trans k₁) (r.trans k₅)
  have hρ := roof_safe p d k₁ k₄
  have hρ' := (roof_bounds p d).2.1
  have z := Nat.mul_le_mul r hρ'
  have z' := Nat.mul_le_mul_left 8 z
  have z'' := Nat.mul_le_mul_left 256 z'
  have ss := (Nat.mul_le_mul z'' hu').trans k₇
  have zb := z''.trans k₆
  have t : 8 * (c * (counter n n).2 * roof n D n) ≤ b := by omega
  have w : c * (counter n n).2 * roof n D n ≤ b := by omega
  exact hM.pair (hu.pair (hR.pair (hρ.pair
    (((Safe.low k₀).times ((Safe.low (by omega)).times
      (hR.times hρ (r.trans k₅) (hρ'.trans k₁) w) (by omega) w t) k₀ t zb).times
      hu zb (hu'.trans nb) ss))))

end FastLDMI.Steps.Arithmetic
