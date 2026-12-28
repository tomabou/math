import GMP.Near.Scale.Absorb

/-!
# Charging both kinds of universal table
-/

namespace GMP.Near.Scale

open GMP.Near.Micro

variable {d : Tiny.Shape} {n a b c M : ℕ}

theorem guide (t : ℕ) : Guide.capacity (Guide.header t) = (t+1)*2^((t+1)^2) := by
  simp only [Guide.capacity,Guide.header,Nat.mul_assoc]
  rw [← pow_succ,← pow_mul,sq]

theorem chips_le (n : ℕ) : span (chip n) ≤ 4*half n := by
  rw [span,base,← pow_add,half,show 4 = (2:ℕ)^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold chip; omega)

def carrier (M : ℕ) := 2^(24*(48*M)^4)

theorem transition_le (h : Tiny.radix d ^ 6 ≤ M * Time.width n) :
    2^(24*Tiny.radix d^4) ≤ carrier M * half n := by
  rw [carrier,half,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (exponent h)

theorem span_le (h : Tiny.radix d ^ 6 ≤ M * Time.width n) :
    2^((d.1+1)^2) ≤ carrier M * half n := by
  have lb : d.1+1 ≤ Tiny.radix d := by unfold Tiny.radix; omega
  have ord := (Nat.pow_le_pow_left lb 2).trans
    (Nat.pow_le_pow_right (by omega) (show 2 ≤ 4 by decide))
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (transition_le h)
  omega

theorem width_constant (hn : 0 < n) (h : Tiny.radix d ^ 6 ≤ M * Time.width n) :
    chip n + Tiny.radix d + 1 ≤ (M+3)*Time.width n := by
  have t := Time.width_pos hn
  have u := (Nat.le_self_pow (by decide : (6:ℕ) ≠ 0) _).trans h
  rw [Nat.add_mul]
  unfold chip
  omega

theorem estimates (M p q : ℕ) : ∃ C : ℕ, ∀ n d, 0 < n → Tiny.radix d ^ 6 ≤ M * Time.width n →
    Tiny.work d p + Short.universal (chip n) d.1 q ≤ C*n := by
  obtain ⟨F,main⟩ := normalize (M+3) (carrier M+1) p
  obtain ⟨G,other⟩ := normalize (M+3) (4+carrier M+2) (q+1)
  refine ⟨F+G,?_⟩
  intro n d hn h
  let t := chip n + Tiny.radix d + 1
  have low : 1 ≤ half n := Nat.one_le_two_pow
  have pos : 1 ≤ t := Nat.succ_pos _
  have w := width_constant hn h
  change t ≤ _ at w
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · apply main _ _ _ hn (le_trans _ w)
    · have := transition_le h
      rw [Nat.add_mul,Nat.one_mul]
      omega
    unfold t
    omega
  have a := chips_le n
  have b := span_le h
  have debit : span (chip n) + 2^((d.1+1)^2) + 2 ≤ (4+carrier M+2)*half n := by
    rw [Nat.add_mul,Nat.add_mul]
    omega
  refine le_trans ?_ (other _ _ _ hn w debit)
  rw [Short.universal,guide,pow_succ t q,Nat.mul_assoc]
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left (by unfold t Tiny.radix; omega) _
  have h1 := Nat.le_mul_of_pos_left (span (chip n)) pos
  have h2 := Nat.mul_le_mul_right (2^((d.1+1)^2))
    (show d.1+1 ≤ t by unfold t Tiny.radix; omega)
  rw [Nat.mul_add,Nat.mul_add]
  omega

end GMP.Near.Scale
