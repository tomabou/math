import Rank2.Prime.ExponentZeroPad
import Rank2.Prime.ExponentPencil

/-! For the second pencil there is only one candidate maximal minor, because all
rows and columns outside the chosen ranges vanish identically. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}
  {I : Fin r ↪ Fin n} {J : Fin r ↪ Fin p} {y : Primal.Report n p m}

theorem region (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (a : Data n p m K) (t : Support m) :
    (symbolic (input a y) t).submatrix (select m I) (select m J) =
      border a y.2.1 t I J := by
  have hi (i : Fin r) := (hI (I i)).mpr ⟨i,rfl⟩
  have hj (j : Fin r) := (hJ (J j)).mpr ⟨j,rfl⟩
  ext i j : 1
  rcases i with i | i <;> rcases j with j | j
  · simp [moving_at,border,Matrix.diagonal_apply]
  · simp [right_at,border,constant,hj]
  · simp [left_at,border,constant,hi]
    split <;> simp
  · simp [left_at,border,constant,hi,hj]

theorem omitted {u : Support n} (hI : Primal.Names u I)
    (i : Fin (side n m)) (hi : i ∉ Set.range (select m I)) :
    ∃ j, i = number n m (.inr j) ∧ u j = false := by
  obtain ⟨x,rfl⟩ := (number n m).surjective i
  rcases x with x | x
  · exact (hi ⟨.inl x,rfl⟩).elim
  refine ⟨x,rfl,Bool.eq_false_iff.mpr fun hu => ?_⟩
  obtain ⟨z,rfl⟩ := (hI x).mp hu
  exact hi ⟨.inr z,rfl⟩

theorem padded (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (a : Data n p m K) (t : Support m) :
    Pencil.rank (input a y) t = fracRank (border a y.2.1 t I J) := by
  rw [Pencil.rank,← region hI hJ]
  refine frac_pad _ _ _ ?_ ?_
  · intro i hi j
    obtain ⟨z,rfl,hz⟩ := omitted hI i hi
    obtain ⟨x,rfl⟩ := (number p m).surjective j
    rcases x with x | x <;> simp [left_at,constant,hz]
  · intro j hj i
    obtain ⟨z,rfl,hz⟩ := omitted hJ j hj
    obtain ⟨x,rfl⟩ := (number n m).surjective i
    rcases x with x | x <;> simp [right_at,constant,hz]

theorem full (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (a : Data n p m K) (t : Support m) :
    Pencil.rank (input a y) t = Fintype.card (Axis r m) ↔ (border a y.2.1 t I J).det ≠ 0 := by
  rw [padded hI hJ,frac_square]

theorem shrink (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (a : Data n p m K) (t : Support m) :
    eraseVars t (border a y.2.1 (Support.all m) I J).det = (border a y.2.1 t I J).det := by
  rw [← region hI hJ a (Support.all m),← region hI hJ a t,RingHom.map_det]
  change (((symbolic (input a y) (Support.all m)).map (eraseVars t)).submatrix
    (select m I) (select m J)).det = _
  rw [symbolic_erase _ (Support.le_all t)]

end Rank2.Exponent

