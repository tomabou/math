import FastLDMI.MM.Prefix
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Link the returned masks and numerical rank to Mathlib's matrix rank. -/

namespace FastLDMI.MM.Schur
open Matrix Finset

variable {F : Type} [Field F] [DecidableEq F] {m n r : ℕ}
variable {A : Rect F m n} {G : Rect F n m} {z : Report F m n}

theorem Profile.leading_rank (g : Profile A G) (hr : r ≤ m) :
    (A.submatrix (Fin.castLE hr) id).rank = (marks (diagonalBits (A*G)) hr).card := by
  let s := marks (diagonalBits (A*G)) hr
  let f := rowIndex (diagonalBits (A*G)) hr
  let T := A.submatrix (Fin.castLE hr) id
  have hcard : Fintype.card (↥s) = s.card := Fintype.card_coe _
  apply le_antisymm
  · rw [g.leading_factor hr]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq hcard)
  · have lower : (A.submatrix f id * G.submatrix id f).rank = s.card := by
      rw [g.marked_identity hr, Matrix.rank_one]
      exact hcard
    rw [← lower]
    apply (Matrix.rank_mul_le_left _ _).trans
    exact Matrix.rank_submatrix_le (fun i : ↥s => i.val) (Equiv.refl _) T

theorem ValidReport.row_rank (v : ValidReport A z) (hr : r ≤ m) :
    (A.submatrix (Fin.castLE hr) id).rank = (marks z.2.1.1 hr).card := by
  rw [v.rowFlags]
  exact v.inv.leading_rank hr

theorem ValidReport.column_rank (v : ValidReport A z) (hr : r ≤ n) :
    (A.submatrix id (Fin.castLE hr)).rank = (marks z.2.1.2 hr).card := by
  rw [v.colFlags, ← Matrix.rank_transpose]
  have t := v.inv.transpose.leading_rank hr
  rw [← Matrix.transpose_mul] at t
  exact t

theorem ValidReport.rank (v : ValidReport A z) : z.2.2 = A.rank := by
  rw [v.number]
  exact (v.row_rank (le_refl m)).symm

theorem eliminate_rank {s : Seed} (hs : Good s) (A : Rect F m n) :
    (eliminate s A).value.2.2 = A.rank :=
  (eliminate_valid hs _).rank

end FastLDMI.MM.Schur
