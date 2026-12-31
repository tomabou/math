import Rank2.Large.TrialShift

/-! The numerical window, a shifted submatrix, and the action of the
actual inner matrix can each be computed with small panels. In the
last identity the three products by the thin matrix of generators can
be evaluated by taking sparse linear combinations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer
variable {I J T U K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  {L : Matrix I T K} {R : Matrix T J K} {S C X : Matrix T T K}
  {W B : Finset T} {Y : Finset I} {Z : Finset J}

theorem window_eq (Y : Finset I) (Z : Finset J) (A : Matrix I J K) :
    window Y Z A = A.submatrix (↑) (↑) := by
  rw [window,pick_eq,axes_mul]; rfl

theorem window_mono {Y' : Finset I} {Z' : Finset J}
    (hy : Y' ⊆ Y) (hz : Z' ⊆ Z) (A : Matrix I J K) :
    window Y' Z' A = (window Y Z A).submatrix
      (fun i => ⟨i.1,hy i.2⟩) (fun j => ⟨j.1,hz j.2⟩) := by
  rw [window_eq,window_eq]; rfl

theorem window_transfer (hw : Supported W S) :
    window Y Z (L*S*R) = window Y W L * sectionM S W * window W Z R := by
  conv_lhs => rw [hw.eq]
  simp only [window,embed,Matrix.mul_assoc]

theorem window_advance (hw : Supported W S) :
    window B B (advance C S) = sectionM C B + window B W C * sectionM S W * window W B C := by
  rw [advance,window,Matrix.mul_add,Matrix.add_mul]
  exact congrArg (sectionM C B + ·) (window_transfer hw)

omit [Fintype T] in
theorem embed_supported (W : Finset T) (D : Matrix W W K) :
    Supported W (embed W D) := by
  intro i j h
  rcases h with hi|hj
  · rw [embed,Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.val ≠ i := fun h => hi (h ▸ k.2)
    simp [axes,hne]
  · rw [embed,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.val ≠ j := fun h => hj (h ▸ k.2)
    simp [axes,hne]

theorem inner_action (hw : Supported W S) (q : Matrix Z Y K) (A : Matrix T U K) :
    axes K B * inner C S L R (raise Y Z q) * A =
    axes K B*C*A + window B W C * sectionM S W * (axes K W*C*A) -
      (window B Z R + window B W C * sectionM S W * window W Z R)*q*
        (axes K Y*L*A + window Y W L * sectionM S W * (axes K W*C*A)) := by
  conv_lhs => rw [hw.eq]
  simp only [inner,advance,raise,moveL,moveR,window,embed,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

theorem window_inner (hw : Supported W S) (q : Matrix Z Y K) :
    window B B (inner C S L R (raise Y Z q)) =
    sectionM C B + window B W C * sectionM S W * window W B C -
      (window B Z R + window B W C * sectionM S W * window W Z R)*q*
        (window Y B L + window Y W L * sectionM S W * window W B C) :=
  inner_action hw q _

theorem residual_right {D : Finset T} {P : Matrix D Z K} {N : Matrix J J K} {H : Finset J}
    (hn : N = 1 - pick Rᵀ D * P * axes K Z) :
    window B H (R*Nᵀ) = window B H R - window B Z R * Pᵀ * window D H R := by
  rw [hn,← pick_eq,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose]
  simp only [window,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]

end Rank2.Large
