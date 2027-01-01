import FastLDMI.MM.Schur

/-!
A row rank profile is certified by independence and a reconstruction of
every row from chosen rows of no larger index. In particular every leading
prefix has a basis obtained by restricting the same output mask.
-/

namespace FastLDMI.MM.Schur
open Matrix Finset

variable {F : Type} [Field F] {m n : ℕ}

def supported (bits : Fin m → Bool) (v : Fin m → F) : Prop :=
  ∀ i, bits i = false → v i = 0

structure RowBasis (A : Rect F m n) (bits : Fin m → Bool) : Prop where
  independent : ∀ v : Fin m → F, supported bits v →
    (∀ j, ∑ i, v i * A i j = 0) → ∀ i, v i = 0
  prefixSpan : ∀ i, ∃ w : Fin m → F, supported bits w ∧
    (∀ k, i < k → w k = 0) ∧ ∀ j, ∑ k, w k * A k j = A i j

variable [DecidableEq F] {A : Rect F m n} {G : Rect F n m}

def diagonalBits (P : Sq F m) (i : Fin m) : Bool := decide (P i i ≠ 0)

theorem Front.kept (p : Front A G) {i : Fin m} (h : diagonalBits (A*G) i = true) :
    ∀ k, (A*G) i k = (1 : Sq F m) i k := by
  rcases p.choose i with hz|hu
  · have h0 := mul_zero_col A hz i
    simp [diagonalBits,h0] at h
  · exact hu

theorem Front.omitted (p : Front A G) {i : Fin m} (h : diagonalBits (A*G) i = false) :
    ∀ j, G j i = 0 := by
  rcases p.choose i with hz|hu
  · exact hz
  · simp [diagonalBits,hu] at h

theorem Profile.basis (p : Profile A G) : RowBasis A (diagonalBits (A*G)) where
  independent v hv hz i := by
    have hzero : ∑ l, v l * (A*G) l i = 0 := by
      simp only [Matrix.mul_apply,mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      simp only [← mul_assoc, ← sum_mul, hz, zero_mul]
    have part (l : Fin m) :
        v l * (A*G) l i = if l = i then v i else 0 := by
      cases e : diagonalBits (A*G) l with
      | false =>
        rw [hv l e,zero_mul]
        split
        · rename_i h; subst l; exact (hv _ e).symm
        · rfl
      | true =>
        rw [p.rows.kept e,Matrix.one_apply]
        split <;> simp_all only [mul_one,mul_zero]
    simp only [part, Fintype.sum_ite_eq'] at hzero
    exact hzero
  prefixSpan i := by
    refine ⟨(A*G) i, ?_, p.rows.tri i, ?_⟩
    · exact fun k hk => mul_zero_col A (p.rows.omitted hk) i
    · intro j
      change (A*G*A) i j = A i j
      rw [p.original]

theorem Profile.both (p : Profile A G) :
    RowBasis A (diagonalBits (A*G)) ∧ RowBasis Aᵀ (diagonalBits (G*A)) := by
  refine ⟨p.basis,?_⟩
  have h := p.transpose.basis
  rw [← transpose_mul] at h
  exact h

end FastLDMI.MM.Schur
