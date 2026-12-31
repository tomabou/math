import Rank2.PivotLocal.Panel

/-! Lifting the pivot on a minor with the same rank preserves the selected row and column sets. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}

open Elim
variable {M : Matrix I J K} {Y : Finset I} {Z : Finset J} {Q : Matrix Z Y K}

def ascend (Y : Finset I) (f : Fin r ↪ Y) : Fin r ↪ I :=
  ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective⟩

omit [DecidableEq K] [Fintype I] [Fintype J] in
theorem absent {g : Fin r ↪ Z}
    (h : ∀ i ∉ Set.range g, ∀ j, Q i j = 0)
    (i : J) (hi : i ∉ Set.range (ascend Z g)) (j : I) : raise Y Z Q i j = 0 := by
  rw [raise,Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_eq_zero
  intro a _
  by_cases he : a.val = i
  · have hn : a ∉ Set.range g := by
      rintro ⟨u,rfl⟩
      exact hi ⟨u,he⟩
    simp [Matrix.mul_apply,h _ hn]
  · simp [axes,he]

omit [DecidableEq K] in
theorem window_exact (hY : Seen Y M.mulVecLin.range) (hZ : Seen Z Mᵀ.mulVecLin.range)
    (hq : Pivot (window Y Z M) r Q) : Pivot M r (raise Y Z Q) := by
  obtain ⟨f,q,h⟩ := hq
  refine ⟨ascend Y f,ascend Z q,absent h.offRow,?_,?_,seen_lift hY hZ h.exact⟩
  · intro i hi j
    have he : (raise Y Z Q)ᵀ = raise Z Y Qᵀ := by
      rw [raise,raise,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
        Matrix.mul_assoc]
    exact (congrArg (fun M => M i j) he).trans (absent h.transpose.offRow i hi j)
  · have he : window Y Y (M * raise Y Z Q) = window Y Z M * Q := by
      simp only [window,raise,Matrix.mul_assoc,axes_transpose,Matrix.mul_one]
    rw [window_eq Y Y] at he
    exact (congrArg (fun A => A.submatrix f f) he).trans h.onRows

omit [DecidableEq K] [DecidableEq E] in
theorem spanning_pivot {U : Matrix I E K} {V : Matrix E J K} {L : Matrix E E K}
    (hY : space Uᵀ Y = Uᵀ.mulVecLin.range) (hZ : space V Z = V.mulVecLin.range)
    (hq : Pivot (window Y Z (U*L*V)) r Q) : Pivot (U*L*V) r (raise Y Z Q) := by
  have hy : Seen Y U.mulVecLin.range := by simpa using seen_of_span hY
  have hz : Seen Z Vᵀ.mulVecLin.range := seen_of_span hZ
  apply window_exact _ _ hq
  · rw [Matrix.mul_assoc]
    exact hy.smaller (mul_range _ _)
  · rw [Matrix.transpose_mul]
    exact hz.smaller (mul_range _ _)

end Rank2.PivotLocal
