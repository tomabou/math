import GMP.Panels.ResiduePivot

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}

theorem unique (reg : (A.submatrix u u).det ≠ 0) : Function.Injective u := by
  intro i j eq
  by_contra neq
  exact reg (det_zero_of_row_eq neq (by funext x; simp only [submatrix_apply,eq]))

theorem incident (reg : (A.submatrix u u).det ≠ 0) (i : I) : ∃ j, A (u i) (u j) ≠ 0 := by
  by_contra! nil
  exact reg (det_eq_zero_of_row_eq_zero i nil)

omit [DecidableEq J] in
theorem equivalence (reg : (A.submatrix u u).det ≠ 0) (size : Fintype.card I = Fintype.card J)
    (cover : ∀ i, ∃ j, v j = u i) : ∃ e : I ≃ J, v ∘ e = u := by
  choose f hf using cover
  have inj : Function.Injective f := by
    intro i j eq
    apply unique reg
    rw [←hf,←hf,eq]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩),
    funext hf⟩

theorem relabel (reg : (A.submatrix u u).det ≠ 0) (size : Fintype.card I = Fintype.card J)
    (cover : ∀ i, ∃ j, v j = u i) :
    (A.submatrix v v).det ≠ 0 ∧ after A v = after A u := by
  obtain ⟨e,call⟩ := equivalence reg size cover
  exact reindex e reg call

theorem extend {L : Type} [Fintype L] [DecidableEq L] {x : L → X}
    (reg : (A.submatrix u u).det ≠ 0)
    (step : ((after A u).submatrix v v).det ≠ 0)
    (size : Fintype.card I + Fintype.card J = Fintype.card L)
    (first : ∀ i, ∃ l, x l = u i) (second : ∀ j, ∃ l, x l = v j) :
    (A.submatrix x x).det ≠ 0 ∧ after A x = after (after A u) v := by
  have whole := (border reg v v).trans_ne step
  rw [← stage reg step]
  exact relabel whole ((Fintype.card_sum).trans size) (Sum.rec first second)

theorem vacant [IsEmpty I] (A : Matrix X X Bit) (u : I → X) :
    (A.submatrix u u).det ≠ 0 ∧ after A u = A := by
  constructor
  · simp
  ext i j
  simp [after,Matrix.mul_apply]
end GMP.Panels.Residue
