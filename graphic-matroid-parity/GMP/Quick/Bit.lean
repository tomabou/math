import GMP.Quick.Route

/-! # Prefix invariant and work of one pass -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

attribute [local irreducible] Tour.compose

theorem carry (h : Ready L Q bits r t a) (small : L ≤ 2^bits)
    {b : Atlas} (maps : Maps L (r 0) (r s) b) (size : b.1.size ≤ s*Q+1)
    (go : s + 2^j ≤ t) (hi : j ≤ bits) (div : 2^j ∣ s) :
    let z := compose b (entry a (slot bits (s+2^j) j)) L (bits+1)
    Maps L (r 0) (r (s+2^j)) z.1 ∧ z.1.1.size ≤ (s+2^j)*Q+1 ∧
      z.2+44 ≤ charge bits (t*Q+1) := by
  obtain ⟨rel,nxt⟩ := h.valid.done (s+2^j) (by positivity) go j hi (dvd_add div dvd_rfl)
  rw [Nat.add_sub_cancel] at rel
  have sa := fits (s := s) (by omega) h.space size
  have sb := fits (s := 2^j) (by omega) h.space (nxt.trans (Nat.le_add_right _ 1))
  obtain ⟨m,sz,fee⟩ := maps.compose rel sa sb (small.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ bits)))
  have both : b.1.size + (entry a (slot bits (s+2^j) j)).1.size ≤ (s+2^j)*Q+1 := by
    rw [Nat.add_mul]; omega
  have le := both.trans (Nat.add_le_add_right (Nat.mul_le_mul_right Q go) 1)
  refine ⟨m,sz.trans_le both,?_⟩
  have mono := Nat.mul_le_mul_left (bits+1)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 96 le) 84)
  unfold charge
  omega

end GMP.Tour.Quick
