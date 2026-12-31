import Rank2.Large.TrialRank

/-! Embedding a selected-coordinate projection into a larger field.
This permits the same numerical pivot and the same endpoint quotients
to be used in the symbolic upper bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer Module Submodule
variable {I T K F : Type} [Field K] [Field F] [Fintype I] [DecidableEq I]
  [DecidableEq T] [Fintype T] {J : Finset I} {W : Finset T}
  {P : Matrix I I K} {A : Matrix I T K}

omit [Fintype I] in
theorem axes_map (f : K →+* F) (J : Finset I) :
    (axes K J).map f = axes F J := by
  rw [axes,← Matrix.submatrix_map,Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

omit [DecidableEq I] in
theorem ker_rank_map (f : K →+* F) (P : Matrix I I K) :
    finrank F (LinearMap.ker (P.map f).mulVecLin) =
      finrank K (LinearMap.ker P.mulVecLin) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (P.map f).mulVecLin
  have h₂ := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  have hr := rank_map P f
  unfold Matrix.rank at hr
  rw [hr,finrank_pi] at h₁
  rw [finrank_pi] at h₂
  omega

omit [DecidableEq I] [DecidableEq T] [Fintype T] in
theorem Chart.vanish_columns (h : Chart P J (space A W)) :
    P * pick A W = 0 := by
  ext i j
  have hv : (pick A W).col j ∈ space A W := col_in_space A j.2
  exact congrFun (show (P * pick A W).col j = 0 by
    rw [Matrix.col_mul_eq_mulVec_col,h.kills _ hv]) i

omit [DecidableEq I] [DecidableEq T] [Fintype T] in
theorem columns_kernel (h : P * pick A W = 0) :
    space A W ≤ LinearMap.ker P.mulVecLin := by
  rw [space_range]
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
  change (P * pick A W) *ᵥ x = 0
  rw [h,zero_mulVec]

omit [Fintype T] in
theorem Chart.base (h : Chart P J (space A W)) (f : K →+* F) :
    Chart (P.map f) J (space (A.map f) W) := by
  have hk : P.map f * pick (A.map f) W = 0 := by
    have hv := congrArg (fun X => X.map f) h.vanish_columns
    simpa only [pick,Matrix.map_mul,← Matrix.submatrix_map,Matrix.map_zero _ (map_zero _)] using hv
  have he : space (A.map f) W = LinearMap.ker (P.map f).mulVecLin := by
    apply eq_of_le_of_finrank_eq (columns_kernel hk)
    rw [ker_rank_map,h.kernel]
    exact congrArg (fun G => Ground.r G W) (cols_preserved A f)
  have hp : P * P = P := Matrix.ext_of_mulVec_single fun i => by
    rw [← Matrix.mulVec_mulVec,h.idempotent]
  have hp' := congrArg (fun X => X.map f) hp
  rw [Matrix.map_mul] at hp'
  have hc : axes K J * P = 0 := Matrix.ext_of_mulVec_single fun i => by
    rw [← Matrix.mulVec_mulVec,zero_mulVec]
    exact (zero_on J _).mpr (h.clear _)
  have hc' := congrArg (fun X => X.map f) hc
  rw [Matrix.map_mul,axes_map,Matrix.map_zero _ (map_zero _)] at hc'
  have hu : axes K J * (1 - (axes K J)ᵀ * axes K J) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,axes_transpose,Matrix.one_mul,sub_self]
  have ht : P * (1 - (axes K J)ᵀ * axes K J) = 1 - (axes K J)ᵀ * axes K J := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    apply h.fixes
    rw [← zero_on,Matrix.mulVec_mulVec,hu,zero_mulVec]
  have ht' := congrArg (fun X => X.map f) ht
  simp only [Matrix.map_mul,Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.transpose_map,axes_map] at ht'
  rw [he]
  constructor
  · exact fun _ hx => hx
  · intro x
    apply (zero_on J _).mp
    rw [mulVec_mulVec,hc',zero_mulVec]
  · intro x
    rw [LinearMap.mem_ker,mulVecLin_apply,Matrix.mulVec_sub,Matrix.mulVec_mulVec,hp',sub_self]
  · intro x hx
    have hh : (1 - (axes F J)ᵀ * axes F J) *ᵥ x = x := by
      rw [sub_mulVec,one_mulVec,← mulVec_mulVec,(zero_on J x).mpr hx,mulVec_zero,sub_zero]
    exact calc
      _ = P.map f *ᵥ ((1 - (axes F J)ᵀ * axes F J) *ᵥ x) := by rw [hh]
      _ = _ := by rw [mulVec_mulVec,ht',hh]

omit [DecidableEq T] in
theorem resolves_map {C X S : Matrix T T K} (hs : Resolves C X S) (f : K →+* F) :
    Resolves (C.map f) (X.map f) (S.map f) := by
  constructor
  · simpa only [Matrix.map_add _ (map_add _),Matrix.map_mul] using
      congrArg (fun A => A.map f) hs.left
  · simpa only [Matrix.map_add _ (map_add _),Matrix.map_mul] using
      congrArg (fun A => A.map f) hs.right

omit [DecidableEq T] [Fintype T] in
theorem supported_map {S : Matrix T T K} (hs : Supported W S) (f : K →+* F) :
    Supported W (S.map f) := fun i j h => by rw [Matrix.map_apply,hs i j h,map_zero]

end Rank2.Large
