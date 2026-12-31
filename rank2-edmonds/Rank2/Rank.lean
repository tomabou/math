import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-! Rank and minors, including specialization through a ring homomorphism. -/
set_option autoImplicit false

noncomputable section
namespace Rank2

open Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {K : Type} [Field K]

omit [Fintype I] in
theorem rank_sum_le (A B : Matrix I J K) : (A + B).rank ≤ A.rank + B.rank := by
  have h : (A + B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rw [Matrix.mulVecLin_add]
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  unfold Matrix.rank
  refine (Submodule.finrank_mono h).trans ?_
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right ..

omit [Fintype I] in
theorem rank_change_le (A : Matrix I J K) {r : ℕ}
    (U : Matrix I (Fin r) K) (V : Matrix (Fin r) J K) :
    (A + U * V).rank ≤ A.rank + r := by
  apply (rank_sum_le _ _).trans
  exact Nat.add_le_add_left ((rank_mul_le_left U V).trans
    (by simpa using rank_le_card_width U)) _

theorem full_iff_det {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A.rank = n ↔ A.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hr
    have topRange : A.mulVecLin.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa [Module.finrank_pi, Matrix.rank] using hr
    exact Matrix.mulVec_injective_iff_isUnit.mp
      ((LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr
       (LinearMap.range_eq_top.mp topRange))
  · exact fun h => by simpa using Matrix.rank_of_isUnit _ h

/-- Select a row basis with its cardinality as index. -/
theorem choose_rows (A : Matrix I J K) :
    ∃ r : Fin A.rank → I, (A.submatrix r id).rank = A.rank := by
  classical
  obtain ⟨S, f, hf, hspan, hind⟩ := exists_linearIndependent' K A.row
  let _ := Fintype.ofInjective f hf
  have hrow : LinearIndependent K (A.submatrix f id).row := hind
  have hc : Fintype.card S = A.rank := by
    rw [← hrow.rank_matrix, Matrix.rank_eq_finrank_span_row,
        Matrix.rank_eq_finrank_span_row A]
    exact congrArg (fun U : Submodule K (J → K) => Module.finrank K U) hspan
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hi : LinearIndependent K (A.submatrix (f ∘ e) id).row :=
    hind.comp e e.injective
  exact ⟨_, by rw [hi.rank_matrix, Fintype.card_fin]⟩

theorem exists_minor (A : Matrix I J K) :
    ∃ (i : Fin A.rank → I) (j : Fin A.rank → J), (A.submatrix i j).det ≠ 0 := by
  obtain ⟨i, hi⟩ := choose_rows A
  have ht : (A.submatrix i id)ᵀ.rank = A.rank := by rw [Matrix.rank_transpose, hi]
  have H := choose_rows (A.submatrix i id)ᵀ
  rw [ht] at H
  obtain ⟨j, hj⟩ := H
  exact ⟨i, j, (full_iff_det _).mp (by rw [← Matrix.rank_transpose]; exact hj)⟩

omit [Fintype I] in
theorem minor_le {A : Matrix I J K} {r : ℕ}
    {i : Fin r → I} {j : Fin r → J} (hne : (A.submatrix i j).det ≠ 0) :
    r ≤ A.rank :=
  ((full_iff_det _).mpr hne).symm.le.trans (Matrix.rank_submatrix_le A i j)

variable {R : Type} [CommRing R] [IsDomain R]

/-- Rank over the fraction field, retaining a concrete polynomial matrix. -/
def fracRank (A : Matrix I J R) : ℕ :=
  (A.map (algebraMap R (FractionRing R))).rank

theorem fracRank_minor (A : Matrix I J R) :
    ∃ (i : Fin (fracRank A) → I) (j : Fin (fracRank A) → J),
        (A.submatrix i j).det ≠ 0 := by
  let g := algebraMap R (FractionRing R)
  obtain ⟨i,j,h⟩ := exists_minor (A.map g)
  refine ⟨i,j, fun he => h ?_⟩
  change (g.mapMatrix (A.submatrix i j)).det = 0
  rw [← g.map_det]
  exact (congrArg g he).trans (map_zero g)

omit [Fintype I] in
theorem minor_le_fracRank {A : Matrix I J R} {r : ℕ}
    {i : Fin r → I} {j : Fin r → J} (hne : (A.submatrix i j).det ≠ 0) :
    r ≤ fracRank A := by
  let g := algebraMap R (FractionRing R)
  apply minor_le (A := A.map g) (i := i) (j := j)
  change (g.mapMatrix (A.submatrix i j)).det ≠ 0
  rw [← g.map_det]
  exact fun he => hne ((IsFractionRing.injective R (FractionRing R))
    (he.trans (map_zero g).symm))

theorem specialization_le (A : Matrix I J R) (f : R →+* K) :
    (A.map f).rank ≤ fracRank A := by
  obtain ⟨i,j,h⟩ := exists_minor (A.map f)
  apply minor_le_fracRank (A := A) (i := i) (j := j)
  intro he
  apply h
  change (f.mapMatrix (A.submatrix i j)).det = 0
  rw [← f.map_det, he, map_zero]

theorem fracRank_map_le {S : Type} [CommRing S] [IsDomain S]
    (A : Matrix I J R) (f : R →+* S) : fracRank (A.map f) ≤ fracRank A :=
  specialization_le A ((algebraMap S (FractionRing S)).comp f)

end Rank2
