import GMP.Panels.DivideAxes

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

namespace Axes

variable (d : Axes I m b)

def points (σ : Perm I) (s : Finset I) :=
  s.image d.u ∪ s.image (fun i => d.v (σ.symm i))

omit [Fintype X] [DecidableEq I] [Fintype I] in
theorem row_mem (i : I) : d.u i ∈ d.points σ s ↔ i ∈ s := by
  rw [points,mem_union]
  refine ⟨?_,fun e => .inl (mem_image_of_mem _ e)⟩
  rintro (e|e)
  · obtain ⟨j,m,h⟩ := mem_image.mp e
    exact (d.inject h) ▸ m
  obtain ⟨j,_,h⟩ := mem_image.mp e
  exact (d.apart i _ h.symm).elim

omit [Fintype X] [DecidableEq I] [Fintype I] in
theorem col_mem (i : I) : d.v i ∈ d.points σ s ↔ σ i ∈ s := by
  rw [points,mem_union]
  constructor
  · rintro (e|e)
    · obtain ⟨j,_,h⟩ := mem_image.mp e
      exact (d.apart _ i h).elim
    obtain ⟨j,m,h⟩ := mem_image.mp e
    rw [← d.inject' h,σ.apply_symm_apply]
    exact m
  exact fun e => .inr (mem_image.mpr ⟨σ i,e,congrArg d.v (σ.symm_apply_apply _)⟩)

omit [Fintype X] [DecidableEq I] [Fintype I] in
theorem disjoint {t : Finset I} (sep : Disjoint s t) : Disjoint (d.points σ s) (d.points σ t) := by
  apply Finset.disjoint_left.mpr
  intro x l r
  rcases d.cover x with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Finset.disjoint_left.mp sep ((d.row_mem i).mp l) ((d.row_mem i).mp r)
  exact Finset.disjoint_left.mp sep ((d.col_mem i).mp l) ((d.col_mem i).mp r)

omit [Fintype X] [Fintype I] in
theorem closed (piece : Piece d.row d.col (A.submatrix d.u d.v) σ s) :
    ∀ x ∈ d.points σ s, m x ∈ d.points σ s := by
  intro x e
  rcases d.cover x with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [← d.row_mate,d.row_mem]
    exact (piece.1 i).mpr ((d.row_mem _).mp e)
  rw [← d.col_mate,d.col_mem]
  have g := (piece.2.1 (σ i)).mpr ((d.col_mem _).mp e)
  simpa only [carry,Perm.mul_apply,inv_app] using g

end Axes

end GMP.Panels.Subdivision

