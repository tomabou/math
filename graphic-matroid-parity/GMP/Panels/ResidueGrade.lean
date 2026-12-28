import GMP.Panels.Residue

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}

theorem term {M : Matrix I I Bit} (hit : M.det ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ i, M (σ i) i ≠ 0 := by
  rw [Matrix.det_apply] at hit
  obtain ⟨σ,_,nz⟩ := exists_ne_zero_of_sum_ne_zero hit
  have p : ∏ i, M (σ i) i ≠ 0 := by
    intro zero
    exact nz (by rw [zero,smul_zero])
  exact ⟨σ,fun i => prod_ne_zero_iff.mp p _ (mem_univ i)⟩

theorem cost {p q : I → X} (h : (A.submatrix p q).det ≠ 0) {f g : X → ℕ} {k : ℕ}
    (grade : ∀ i j, A (p i) (q j) ≠ 0 → f (p i) + g (q j) = k) :
    (∑ i, f (p i)) + (∑ i, g (q i)) = Fintype.card I * k := by
  obtain ⟨σ,nz⟩ := term h
  rw [← Equiv.sum_comp σ (fun i => f (p i)),← sum_add_distrib]
  simpa using sum_congr (rfl : univ = (univ : Finset I))
    (fun i _ => grade _ _ (nz i))

theorem carry {f g : X → ℕ} {k : ℕ} {x y : X}
    (reg : (A.submatrix u u).det ≠ 0) (hit : after A u x y ≠ 0)
    (grade : ∀ i j : I ⊕ Unit,
      A (Sum.elim u (fun _ => x) i) (Sum.elim u (fun _ => y) j) ≠ 0 →
      f (Sum.elim u (fun _ => x) i) + g (Sum.elim u (fun _ => y) j) = k) :
    f x + g y = k := by
  have old := cost (f := f) (g := g) reg (fun i j => grade (.inl i) (.inl j))
  have extra := cost (f := f) (g := g) ((single reg x y).trans_ne hit) grade
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    Fintype.card_sum,Fintype.card_unit,Nat.succ_mul] at extra
  omega

theorem complementary {f : X → ℕ} {k : ℕ}
    (reg : (A.submatrix u u).det ≠ 0)
    (grade : ∀ i j, A i j ≠ 0 → f i + f j = k) :
    ∀ i j, after A u i j ≠ 0 → f i + f j = k :=
  fun _ _ hit => carry reg hit (fun _ _ => grade _ _)

theorem transfer {p q : I → X} (h : (A.submatrix p q).det ≠ 0) {f g : X → ℕ}
    (matchOn : ∀ i j, A (p i) (q j) ≠ 0 → f (p i) = g (q j)) :
    (∑ i, f (p i)) = ∑ i, g (q i) := by
  obtain ⟨σ,nz⟩ := term h
  rw [← Equiv.sum_comp σ (fun i => f (p i))]
  exact sum_congr rfl (fun i _ => matchOn _ _ (nz i))

theorem inherited {f : X → ℕ}
    (reg : (A.submatrix u u).det ≠ 0) (grade : ∀ i j, A i j ≠ 0 → f i = f j) :
    ∀ i j, after A u i j ≠ 0 → f i = f j := by
  intro i j hit
  have extra := transfer (f := f) (g := f) ((single reg i j).trans_ne hit) (fun _ _ => grade _ _)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique] at extra
  exact Nat.add_left_cancel extra

end GMP.Panels.Residue
