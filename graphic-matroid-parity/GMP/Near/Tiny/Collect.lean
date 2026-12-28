import GMP.Near.Tiny.Bits

/-!
# Uniform cost and content of a binary table mask
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {X : Type} {n : X → ℕ} {f : X × ℕ → Run Bool}

theorem fixed_charge {Y : Type} (n : X → ℕ) {g : X → Y} (p : Formula Bit g) :
    ∃ C, ∀ x, ((Code.fixed n p).run x).2 ≤ C := by
  obtain ⟨C,b⟩ := p.bounded
  exact ⟨C+1,fun x => by simp only [Code.fixed,Cost.bind,ret]; have := b x; omega⟩

theorem bits_price (len : Formula Bit n) (f : X × ℕ → Run Bool) :
    ∃ C, ∀ x p, (∀ i < n x, (f (x,i)).2 ≤ p) →
      (bits len f x).2 ≤ C+n x*(p+C) := by
  obtain ⟨A,lenB⟩ := fixed_charge n len
  obtain ⟨B,init⟩ := fixed_charge n (seedFormula X)
  obtain ⟨D,tick⟩ := fixed_charge (fun _ => 0) (insertFormula X)
  refine ⟨A+B+D+4,?_⟩
  intro x p bound
  have cost :
      (loop (n x) (body (bitStep f) x) (0,1)).2 ≤ 1+n x*(p+D+1+2) := by
    apply (loop_bound (fun _ _ => True) trivial ?_).2
    intro i hi a _
    have h := tick ((x,i,a),(f (x,i)).1)
    have := bound i hi
    refine ⟨trivial,?_⟩
    simp only [body,bitStep,Fixed.pass,Cost.bind_cost,readBit]
    omega
  have u := lenB x
  have v := init x
  have le := Nat.mul_le_mul_left (n x) (show p+D+1+2 ≤ p+(A+B+D+4) by omega)
  simp only [bits,execute,Cost.bind_cost,Code.value]
  omega

structure Collected (n : ℕ) (P : ℕ → Prop) (b : ℕ) : Prop where
  width : b < 2^n
  bit : ∀ i < n, field 2 b i = 1 ↔ P i

theorem bits_spec (len : Formula Bit n) (f : X × ℕ → Run Bool) :
    ∃ C, ∀ x p (P : ℕ → Prop),
    (∀ i < n x, ((f (x,i)).1 = true ↔ P i) ∧ (f (x,i)).2 ≤ p) →
    Collected (n x) P (bits len f x).1 ∧ (bits len f x).2 ≤ C+n x*(p+C) := by
  obtain ⟨C,time⟩ := bits_price len f
  refine ⟨C,?_⟩
  intro x p P h
  refine ⟨?_,time x p (fun i hi => (h i hi).2)⟩
  have fit : ∀ i < n x, bitAt f x i < 2 := by
    intro i _
    unfold bitAt
    cases (f (x,i)).1 <;> decide
  rw [bits_value]
  refine ⟨encode_lt (by decide) fit,?_⟩
  intro i hi
  rw [field_encode (by decide) fit hi,← (h i hi).1,bitAt]
  cases (f (x,i)).1 <;> decide

end GMP.Near.Tiny
