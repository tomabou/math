import Rank2.Large.Column
import Rank2.Generic

/-! Contraction, changes of output coordinates, and loss after completing
a numerical pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Module Submodule Matrix
variable {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] [FiniteDimensional K V]

theorem dim_map (f : V →ₗ[K] W) (U : Submodule K V) :
    finrank K (U.map f) + finrank K (U ⊓ LinearMap.ker f : Submodule K V) = finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp U.subtype)
  rw [LinearMap.range_comp,U.range_subtype, LinearMap.ker_comp] at h
  have hg := LinearMap.finrank_range_of_inj
    (f := U.subtype.comp ((LinearMap.ker f).comap U.subtype).subtype)
    (U.subtype_injective.comp (Submodule.subtype_injective _))
  rw [LinearMap.range_comp,Submodule.range_subtype, Submodule.map_comap_eq,U.range_subtype] at hg
  rw [hg]
  exact h

theorem dim_kernel_loss (f : V →ₗ[K] W) (U : Submodule K V) :
    finrank K U ≤ finrank K (U.map f) + finrank K (LinearMap.ker f) := by
  rw [← dim_map f U]
  exact Nat.add_le_add_left (Submodule.finrank_mono inf_le_right) _

variable {I J E T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq E]
  {A : Matrix I E K} {P : Matrix J I K} {S : Finset E}

omit [DecidableEq E] [Fintype J] in
theorem space_map (P : Matrix J I K) (A : Matrix I E K) (S : Finset E) :
    space (P*A) S = (space A S).map P.mulVecLin := by
  have hc : (P*A).col = P.mulVecLin ∘ A.col := funext fun _ => col_mul_eq_mulVec_col
  simp only [space, hc, LinearMap.map_span, Set.image_image]
  rfl

omit [DecidableEq E] [Fintype I] in
theorem space_range (A : Matrix I E K) (S : Finset E) :
    space A S = (A.submatrix id ((↑) : S → E)).mulVecLin.range := by
  rw [range_mulVecLin]
  unfold space
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,y.2,rfl⟩

omit [Fintype T] in
theorem cols_map_loss (P : Matrix J I K) (A : Matrix I E K) (S : Finset E) :
    (cols A).r S ≤ (cols (P*A)).r S + finrank K (LinearMap.ker P.mulVecLin) := by
  change finrank K (space A S) ≤ finrank K (space (P*A) S) + _
  rw [space_map]
  exact dim_kernel_loss _ _

theorem cols_contract (h : LinearMap.ker P.mulVecLin = space A S) :
    cols (P*A) = (cols A).contract S := by
  suffices hf : (cols (P*A)).r = ((cols A).contract S).r by
    generalize cols (P*A) = G at *
    generalize (cols A).contract S = H at *
    cases G; cases H; congr
  funext B
  have hd := dim_map P.mulVecLin (space A (S ∪ B))
  rw [h,inf_eq_right.mpr (space_mono A Finset.subset_union_left)] at hd
  have hm : (space A S).map P.mulVecLin = ⊥ := by
    rw [← h]
    exact bot_unique (Submodule.map_le_iff_le_comap.mpr le_rfl)
  rw [space_union,Submodule.map_sup,hm,bot_sup_eq,← space_map, ← space_union] at hd
  change finrank K (space (P*A) B) = finrank K (space A (S ∪ B)) - finrank K (space A S)
  omega


theorem projector_kernel [DecidableEq I] {X : Matrix I J K} {Q : Matrix J I K}
    (h : X*Q*X = X) :
    LinearMap.ker (1-X*Q).mulVecLin = X.mulVecLin.range := by
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply,sub_mulVec,one_mulVec,sub_eq_zero]
  constructor
  · intro e
    exact ⟨Q *ᵥ v,by rw [mulVecLin_apply,mulVec_mulVec]; exact e.symm⟩
  · rintro ⟨y,rfl⟩
    rw [mulVecLin_apply,mulVec_mulVec,h]

theorem projection [DecidableEq I] {Q : Matrix S I K}
    (h : let X := A.submatrix id ((↑) : S → E)
         X*Q*X = X) :
    cols ((1-A.submatrix id ((↑) : S → E)*Q)*A) = (cols A).contract S := by
  apply cols_contract
  rw [space_range]
  exact projector_kernel h

theorem cols_after_pivot [DecidableEq I] (L : Matrix I E K)
    {F : Matrix I T K} {Q : Matrix T I K} (h : F*Q*F = F) (S : Finset E) :
    (cols L).r S ≤ (cols (Compress.left F Q L)).r S + F.rank := by
  have hl := cols_map_loss (1-F*Q) L S
  rw [projector_kernel h,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at hl
  exact hl

theorem cols_preserved (L : Matrix I E K) {F : Type} [Field F] (f : K →+* F) :
    cols (L.map f) = cols L := by
  suffices h : (cols (L.map f)).r = (cols L).r by
    generalize cols (L.map f) = G at *
    generalize cols L = H at *
    cases G; cases H; congr
  funext S
  rw [cols_r,cols_r,Matrix.submatrix_map]
  exact rank_map _ _

end Rank2.Large

