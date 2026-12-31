import Rank2.Rank

/-! Keeping the original row and column labels, with zero padding, avoids computing
a permutation or a packed index map in the circuit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Matrix Finset

variable {T U V K : Type} [Field K] [Fintype T] [Fintype V]

theorem rank_square [DecidableEq T] (M : Matrix T T K) :
    M.rank = Fintype.card T ↔ M.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hr
    have topRange : M.mulVecLin.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa [Module.finrank_pi, Matrix.rank] using hr
    exact Matrix.mulVec_injective_iff_isUnit.mp
      ((LinearMap.injective_iff_surjective (f := M.mulVecLin)).mpr
       (LinearMap.range_eq_top.mp topRange))
  · exact Matrix.rank_of_isUnit _

theorem inject_pad (M : Matrix U V K) (I : T ↪ U)
    (h : ∀ i, i ∉ Set.range I → ∀ j, M i j = 0) :
    M.rank ≤ (M.submatrix I id).rank := by
  classical
  let F : Matrix U T K := Matrix.of fun i j => if I j = i then 1 else 0
  have hx : M = F * M.submatrix I id := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ Set.range I
    · obtain ⟨k,rfl⟩ := hi
      simp [F,I.injective.eq_iff,ite_mul]
    have hn : ∀ k, I k ≠ i := fun k he => hi ⟨k,he⟩
    simp [h i hi,F,hn]
  exact (congrArg Matrix.rank hx).le.trans (rank_mul_le_right F (M.submatrix I id))

theorem rank_pad (M : Matrix U V K) (I : T ↪ U) (J : T ↪ V)
    (h : ∀ i, i ∉ Set.range I → ∀ j, M i j = 0)
    (k : ∀ j, j ∉ Set.range J → ∀ i, M i j = 0) :
    M.rank = (M.submatrix I J).rank := by
  refine le_antisymm ((inject_pad M I h).trans ?_) (rank_submatrix_le ..)
  rw [← rank_transpose,← rank_transpose (M.submatrix I J)]
  exact inject_pad _ J (fun j hj i => k j hj _)

theorem frac_pad {R : Type} [CommRing R] [IsDomain R] (M : Matrix U V R)
    (I : T ↪ U) (J : T ↪ V)
    (h : ∀ i, i ∉ Set.range I → ∀ j, M i j = 0)
    (k : ∀ j, j ∉ Set.range J → ∀ i, M i j = 0) :
    fracRank M = fracRank (M.submatrix I J) := by
  let f := algebraMap R (FractionRing R)
  exact rank_pad (M.map f) I J
    (fun i hi j => by rw [Matrix.map_apply,h i hi j,map_zero])
    (fun j hj i => by rw [Matrix.map_apply,k j hj i,map_zero])

theorem frac_square {R : Type} [CommRing R] [IsDomain R] [DecidableEq T]
    (M : Matrix T T R) : fracRank M = Fintype.card T ↔ M.det ≠ 0 := by
  let f := algebraMap R (FractionRing R)
  change (f.mapMatrix M).rank = _ ↔ _
  rw [rank_square,← f.map_det]
  exact not_congr ((IsFractionRing.injective R (FractionRing R)).eq_iff'
    (show f 0 = 0 by rw [map_zero]))

end Rank2.Exponent

