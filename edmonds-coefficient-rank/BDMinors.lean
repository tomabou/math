import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.FractionRing

/-! # Rank of a polynomial matrix and specialization over infinite fields -/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

variable {F J K I : Type*} [Field F] [Fintype J] [Fintype K]

omit [Fintype J] in
theorem subRank (M : Matrix J K F) {u v : Type*} [Fintype u] [Fintype v]
    (a : u → J) (b : v → K) : (M.submatrix a b).rank ≤ M.rank := by
  have l : (M.submatrix a id).rank ≤ M.rank :=
    Matrix.rank_submatrix_le a (Equiv.refl _) M
  have r := Matrix.rank_submatrix_le b (Equiv.refl _) (M.submatrix a id).transpose
  rw [Matrix.rank_transpose] at r
  rw [← Matrix.rank_transpose]
  exact r.trans l

theorem rowsOfRank (M : Matrix J K F) (n : ℕ) (h : M.rank = n) :
    ∃ a : Fin n → J, (M.submatrix a id).rank = n := by
  classical
  obtain ⟨T,f,inj,span,li⟩ := exists_linearIndependent' F M.row
  letI := Fintype.ofInjective f inj
  have sz : Fintype.card T = n := by
    have b : LinearIndependent F (M.submatrix f id).row := li
    rw [← b.rank_matrix,Matrix.rank_eq_finrank_span_row]
    change Module.finrank F (Submodule.span F (Set.range (M.row ∘ f))) = _
    rw [span,← Matrix.rank_eq_finrank_span_row,h]
  let e := (Fintype.equivFinOfCardEq sz).symm
  refine ⟨f ∘ e,?_⟩
  have b : LinearIndependent F (M.submatrix (f ∘ e) id).row := li.comp e e.injective
  rw [b.rank_matrix,Fintype.card_fin]

omit [Fintype K] in
theorem rankDet [DecidableEq J] (A : Matrix J J F) :
    A.rank = Fintype.card J ↔ A.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  refine ⟨?_,Matrix.rank_of_isUnit A⟩
  intro h
  have tr : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact h
  rw [← Matrix.mulVec_injective_iff_isUnit]
  exact (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr
    (LinearMap.range_eq_top.mp tr)

theorem minorOfRank (M : Matrix J K F) (n : ℕ) (h : M.rank = n) :
    ∃ (a : Fin n → J) (b : Fin n → K), (M.submatrix a b).det ≠ 0 := by
  obtain ⟨a,ha⟩ := rowsOfRank M n h
  obtain ⟨b,hb⟩ := rowsOfRank (M.submatrix a id).transpose n (by rwa [Matrix.rank_transpose])
  refine ⟨a,b,?_⟩
  rw [← rankDet,Fintype.card_fin,← Matrix.rank_transpose]
  exact hb

omit [Fintype J] in
theorem minorBound (M : Matrix J K F) {n : ℕ} {a : Fin n → J} {b : Fin n → K}
    (ne : (M.submatrix a b).det ≠ 0) : n ≤ M.rank := by
  have u := subRank M a b
  rwa [(rankDet _).mpr ne,Fintype.card_fin] at u

abbrev PencilRing (I F : Type*) [Field F] := MvPolynomial I F
abbrev RF (I F : Type*) [Field F] := FractionRing (PencilRing I F)

def commRank (M : Matrix J K (PencilRing I F)) :=
  (M.map (algebraMap (PencilRing I F) (RF I F))).rank

def atPoint (M : Matrix J K (PencilRing I F)) (x : I → F) := M.map (MvPolynomial.eval x)

theorem rankMinors {R : Type*} [CommRing R] (M : Matrix J K R)
    {B : Type*} [Field B] (f : R →+* B) (n : ℕ) (h : (M.map f).rank = n) :
    ∃ (a : Fin n → J) (b : Fin n → K), f (M.submatrix a b).det ≠ 0 := by
  obtain ⟨a,b,ne⟩ := minorOfRank _ n h
  refine ⟨a,b,?_⟩
  rw [RingHom.map_det]
  exact ne

theorem point_le_comm (M : Matrix J K (PencilRing I F)) (x : I → F) :
    (atPoint M x).rank ≤ commRank M := by
  let f := algebraMap (PencilRing I F) (RF I F)
  obtain ⟨a,b,h⟩ := rankMinors M (MvPolynomial.eval x) (atPoint M x).rank rfl
  have ne : (M.submatrix a b).det ≠ 0 := fun z => h (by rw [z,map_zero])
  have hn : f (M.submatrix a b).det ≠ 0 := by
    intro u
    exact ne ((IsFractionRing.injective (PencilRing I F) (RF I F)) (u.trans (map_zero f).symm))
  rw [RingHom.map_det] at hn
  exact minorBound (M.map f) (a := a) (b := b) hn

theorem comm_attained [Infinite F] (M : Matrix J K (PencilRing I F)) :
    ∃ x, (atPoint M x).rank = commRank M := by
  let f := algebraMap (PencilRing I F) (RF I F)
  obtain ⟨a,b,h⟩ := rankMinors M f (commRank M) rfl
  have ex : ∃ x, MvPolynomial.eval x (M.submatrix a b).det ≠ 0 := by
    by_contra! bad
    have z : (M.submatrix a b).det = 0 :=
      MvPolynomial.funext fun x => (bad x).trans (map_zero _).symm
    exact h (by rw [z,map_zero])
  obtain ⟨x,ne⟩ := ex
  rw [RingHom.map_det] at ne
  exact ⟨x,le_antisymm (point_le_comm _ _) (minorBound _ (a := a) (b := b) ne)⟩

end BoundedRank
