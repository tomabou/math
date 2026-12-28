import GMP.Near.Scale.Universal

/-!
# Initialization bound for the direct tables
-/

namespace GMP.Near.Scale

open GMP.Near.Bins

private theorem pay {n N Z A C H x : ℕ} (hn : 0 < n) (h : x ≤ C*n) :
    A*(x+N+Z+1+1)+H*(2*Z) ≤ (A*(C+2)+H*2)*(n+N+Z) := by
  have base := Nat.mul_le_mul_left C (show n ≤ n+N+Z by omega)
  have m := Nat.mul_le_mul_left A
    (show x+N+Z+1+1 ≤ (C+2)*(n+N+Z) by rw [Nat.add_mul]; omega)
  rw [Nat.add_mul,Nat.mul_assoc A,Nat.mul_assoc H]
  exact Nat.add_le_add m (Nat.mul_le_mul_left H (Nat.mul_le_mul_left 2 (by omega)))

theorem opening (a c : ℕ) (r : Tiny.Rates) :
    ∃ C, ∀ n b d z, 0 < n → 0 < b → b^10000 ≤ Time.width n →
    d.1 ≤ a*period n b → d.2 ≤ c*b →
    Tiny.openingCost r d (chip n) z ≤ C*(n+owners (file z)+Bins.length z) := by
  obtain ⟨C,t⟩ := estimates (constant a c) r.exponent r.degree
  refine ⟨r.setup*(C+2)+r.credit*2,?_⟩
  intro n b d z hn hb cut nodes slots
  have size := radix_bound (d := d) hn hb cut nodes slots
  have pay' := pay (N := owners (file z)) (Z := Bins.length z) (A := r.setup)
    (H := r.credit) hn (t n d hn size)
  simp only [Tiny.openingCost,Tiny.budget,Short.costSize,← Nat.add_assoc]
  exact pay'

end GMP.Near.Scale
