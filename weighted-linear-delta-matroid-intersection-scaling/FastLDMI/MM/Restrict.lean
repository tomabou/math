import FastLDMI.MM.Correct
import FastLDMI.MM.Elimination

/-! Cropping the generalized inverse of a zero extension preserves both
the projection identity and the increasing order of the selected basis. -/

namespace FastLDMI.MM.Schur
open Matrix Finset

variable {F : Type} [Field F] {m n u v : ℕ}

def reshape (u v : ℕ) (A : Rect F m n) : Rect F u v :=
  Matrix.of (resizeSpec A u v)

theorem reshape_transpose (u v : ℕ) (A : Rect F m n) :
    (reshape u v A)ᵀ = reshape v u Aᵀ := by
  ext i j
  simp only [reshape, resizeSpec, Matrix.of_apply, transpose_apply]
  split_ifs <;> rfl

theorem crop_at (hm : m ≤ u) (hn : n ≤ v) (G : Rect F u v) (i : Fin m) (j : Fin n) :
    reshape m n G i j = G (Fin.castLE hm i) (Fin.castLE hn j) := by
  simp only [reshape, Matrix.of_apply, resizeSpec, dif_pos (i.isLt.trans_le hm),
    dif_pos (j.isLt.trans_le hn)]
  rfl

theorem pad_at (hm : m ≤ u) (hn : n ≤ v) (A : Rect F m n) (i : Fin m) (j : Fin n) :
    reshape u v A (Fin.castLE hm i) (Fin.castLE hn j) = A i j := by
  simp [reshape, resizeSpec]

theorem prefix_product (hm : m ≤ u) (hn : n ≤ v) (A : Rect F m n) (G : Rect F v u)
    (i j : Fin m) :
    (A * reshape n m G) i j =
      (reshape u v A * G) (Fin.castLE hm i) (Fin.castLE hm j) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ ?_ ?_
  · intro k hk
    have hk' : ¬k.val < n := fun h => hk ⟨⟨k.val,h⟩,rfl⟩
    simp [reshape,resizeSpec,hk']
  · intro k
    rw [crop_at hn hm, pad_at hm hn]

theorem Front.crop (hm : m ≤ u) (hn : n ≤ v) {A : Rect F m n} {G : Rect F v u}
    (g : Front (reshape u v A) G) : Front A (reshape n m G) where
  tri i j h := by
    rw [prefix_product hm hn]
    exact g.tri _ _ h
  choose i := by
    rcases g.choose (Fin.castLE hm i) with hz|hu
    · left
      intro j
      rw [crop_at hn hm,hz]
    · right
      intro k
      rw [prefix_product hm hn,hu]
      simp only [Matrix.one_apply,Fin.castLE_inj]

theorem Profile.crop (hm : m ≤ u) (hn : n ≤ v) {A : Rect F m n} {G : Rect F v u}
    (g : Profile (reshape u v A) G) : Profile A (reshape n m G) where
  rows := g.rows.crop hm hn
  cols := by
    rw [reshape_transpose]
    apply Front.crop hn hm
    rw [← reshape_transpose]
    exact g.cols
  done := by
    rw [residual,sub_eq_zero]
    ext i j
    symm
    calc
      _ = (reshape u v A * G * reshape u v A) (Fin.castLE hm i) (Fin.castLE hn j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ ?_ ?_
        · intro k hk
          have hk' : ¬k.val < m := fun h => hk ⟨⟨k.val,h⟩,rfl⟩
          simp [reshape,resizeSpec,hk']
        · intro k
          rw [prefix_product hm hn, pad_at hm hn]
      _ = A i j := by rw [g.original,pad_at hm hn]

end FastLDMI.MM.Schur
