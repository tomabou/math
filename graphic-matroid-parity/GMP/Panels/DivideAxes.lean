import GMP.Panels.Divide

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

namespace Axes

variable (d : Axes I m b)

omit [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I] in
theorem apart (i j : I) : d.u i ≠ d.v j :=
  fun e => d.right j (e ▸ d.left i)

omit [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I] in
theorem bijective : Function.Bijective (Sum.elim d.u d.v) := by
  constructor
  · rintro (i|j) (x|y) e
    · exact congrArg inl (d.inject e)
    · exact (d.apart i y e).elim
    · exact (d.apart x j e.symm).elim
    exact congrArg inr (d.inject' e)
  intro x
  rcases d.cover x with ⟨i,e⟩|⟨j,e⟩
  · exact ⟨inl i,e⟩
  exact ⟨inr j,e⟩

variable (H : Divisible A m b)
include H

omit [DecidableEq I] [Fintype I] in
theorem mirrors : Function.Involutive d.row ∧ Function.Involutive d.col ∧ ∀ i, d.col i ≠ i := by
  refine ⟨fun i => d.inject ?_,fun i => d.inject' ?_,?_⟩
  · rw [d.row_mate,d.row_mate,H.invol]
  · rw [d.col_mate,d.col_mate,H.invol]
  intro i e
  exact d.right i (H.fixed _ ((d.col_mate i).symm.trans (congrArg d.v e)))

omit [DecidableEq I] [Fintype I] in
theorem zero_row (i j : I) : A (d.u i) (d.u j) = 0 :=
  of_not_not fun nz => (H.swaps _ _ nz).mp (d.left i) (d.left j)

omit [DecidableEq I] [Fintype I] in
theorem zero_col (i j : I) : A (d.v i) (d.v j) = 0 :=
  of_not_not fun nz => d.right i ((H.swaps _ _ nz).mpr (d.right j))

theorem regular : (A.submatrix d.u d.v).det ≠ 0 := by
  have eq := det_submatrix_equiv_self (Equiv.ofBijective _ d.bijective) A
  exact (Residue.skew_criterion H.symmetric (d.zero_row H) (d.zero_col H)).mp (eq.trans_ne H.regular)

theorem fixed_count : (singles d.row).card = (univ.filter (fun x => m x = x)).card := by
  have eq : (singles d.row).image d.u = (univ.filter (fun x => m x = x)) := by
    ext x
    simp only [mem_image,singles,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,e,rfl⟩
      rw [← d.row_mate,e]
    intro fixed
    rcases d.cover x with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact ⟨i,d.inject ((d.row_mate i).trans fixed),rfl⟩
    exact (d.right _ (H.fixed _ fixed)).elim
  rw [←eq,card_image_of_injective _ d.inject]

end Axes

end GMP.Panels.Subdivision

