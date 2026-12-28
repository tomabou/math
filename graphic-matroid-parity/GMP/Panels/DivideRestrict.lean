import GMP.Panels.DivideSet

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

omit [Fintype X] in
theorem image_regular {u : I → X} (reg : (A.submatrix u u).det ≠ 0) :
    let S := univ.image u
    (A.submatrix (Subtype.val : ↥S → X) Subtype.val).det ≠ 0 := by
  intro S
  apply (Residue.relabel (v := (Subtype.val : ↥S → X)) reg _ _).1
  · rw [Fintype.card_coe,show S = _ from rfl,
      card_image_of_injective _ (Residue.unique reg),card_univ]
  exact fun i => ⟨⟨_,mem_image_of_mem u (mem_univ i)⟩,rfl⟩

namespace Axes

variable (d : Axes I m b)

omit [Fintype X] [DecidableEq I] [Fintype I] in
theorem covering (σ : Perm I) (s : Finset I) :
    univ.image (Sum.elim (fun i : ↥s => d.u i.val) (fun i : ↥s => d.v (σ.symm i.val))) =
      d.points σ s := by
  ext x
  simp only [mem_image,mem_univ,true_and,Sum.exists]
  rcases d.cover x with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [d.row_mem]
    refine ⟨?_,fun e => .inl ⟨⟨i,e⟩,rfl⟩⟩
    rintro (⟨j,t⟩|⟨j,t⟩)
    · exact (d.inject t) ▸ j.property
    exact (d.apart _ _ t.symm).elim
  rw [d.col_mem]
  refine ⟨?_,fun e => .inr ⟨⟨_,e⟩,congrArg d.v (σ.symm_apply_apply i)⟩⟩
  rintro (⟨j,t⟩|⟨j,t⟩)
  · exact (d.apart _ _ t).elim
  rw [←d.inject' t,σ.apply_symm_apply]
  exact j.property

variable (H : Divisible A m b) (piece : Piece d.row d.col (A.submatrix d.u d.v) σ s)
include H piece

omit [Fintype I] in
theorem two : ((d.points σ s).filter (fun x => m x = x)).card = 2 := by
  have eq : (d.points σ s).filter (fun x => m x = x) =
      (s.filter (fun i => d.row i = i)).image d.u := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨mem,e⟩
      rcases d.cover x with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ⟨i,mem_filter.mpr ⟨(d.row_mem i).mp mem,d.inject ((d.row_mate i).trans e)⟩,rfl⟩
      exact (d.right _ (H.fixed _ e)).elim
    rintro ⟨i,mem,rfl⟩
    exact ⟨(d.row_mem i).mpr (mem_filter.mp mem).1,
      (d.row_mate i).symm.trans (congrArg d.u (mem_filter.mp mem).2)⟩
  rw [eq,card_image_of_injective _ d.inject,piece.2.2.1]

omit [Fintype I] in
theorem section_of : Section A m (d.points σ s) := by
  refine ⟨d.closed piece,d.two H piece,?_⟩
  let l := fun i : ↥s => d.u i.val
  let r := fun i : ↥s => d.v (σ.symm i.val)
  have reg : (A.submatrix (Sum.elim l r) (Sum.elim l r)).det ≠ 0 :=
    (Residue.skew_criterion H.symmetric (fun _ _ => d.zero_row H _ _)
      (fun _ _ => d.zero_col H _ _)).mpr piece.2.2.2
  rw [← d.covering σ s]
  exact image_regular reg

end Axes

end GMP.Panels.Subdivision

