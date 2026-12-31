import Rank2.Internal.ThreeGrid
import Mathlib.FieldTheory.Finite.Basic

/-! A single variable with rank-two coefficient over the binary field.
The two notions of maximum rank already differ on a diagonal pencil. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil.Binary
open MvPolynomial

def exampleData : Data 2 2 1 (ZMod 2) :=
  (fun i j => if i = 1 ∧ j = 1 then 1 else 0,
   fun _ i j => if i = j then 1 else 0,
   fun _ i j => if i = j then 1 else 0)

theorem diagonal (x : Fin 1 → ZMod 2) :
    atPoint exampleData (Support.all 1) x = !![x 0,0;0,1+x 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atPoint,entry,exampleData,Support.all]

theorem symbolic_diagonal :
    symbolic exampleData (Support.all 1) = !![X 0,0;0,1+X 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symbolic,entry,exampleData,Support.all]

theorem symbolic_rank : rank exampleData (Support.all 1) = 2 := by
  apply Nat.le_antisymm
  · exact (Matrix.rank_le_card_height _).trans (by simp)
  apply minor_le_fracRank (i := id) (j := id)
  rw [Matrix.submatrix_id_id,symbolic_diagonal,Matrix.det_fin_two]
  change X 0 * (1+X 0) - (0 : Pol 1 (ZMod 2)) * 0 ≠ 0
  rw [zero_mul,sub_zero]
  refine mul_ne_zero (X_ne_zero _) ?_
  intro h
  have hh := congrArg (eval (fun _ => (0 : ZMod 2))) h
  simp at hh

theorem numeric_rank (x : Fin 1 → ZMod 2) :
    numeric exampleData (Support.all 1) x = 1 := by
  have hd : ∀ t : ZMod 2, t*(1+t) = 0 := by decide
  have hu := numeric_le exampleData (Support.all 1) x
  rw [symbolic_rank] at hu
  have he : numeric exampleData (Support.all 1) x ≠ 2 := by
    intro h
    have hdet := (full_iff_det _).mp h
    rw [diagonal,Matrix.det_fin_two] at hdet
    simp [hd] at hdet
  have hl : 1 ≤ numeric exampleData (Support.all 1) x := by
    by_cases hx : x 0 = 0
    · apply minor_le (i := fun _ : Fin 1 => 1) (j := fun _ => 1)
      rw [diagonal,Matrix.det_unique]
      simp [hx]
    apply minor_le (i := fun _ : Fin 1 => 0) (j := fun _ => 0)
    rw [diagonal,Matrix.det_unique]
    simpa using hx
  omega

theorem strict :
    rank exampleData (Support.all 1) = 2 ∧
    ∀ x, numeric exampleData (Support.all 1) x = 1 :=
  ⟨symbolic_rank,numeric_rank⟩

end Rank2.Pencil.Binary
