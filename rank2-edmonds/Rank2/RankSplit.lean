import Rank2.Pivot

/-! Generalized Schur rank identities over arbitrary fields. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Matrix

variable {I J U V K : Type} [Field K] [Fintype I] [Fintype J]
    {A : Matrix I J K} {P : Matrix J I K}

theorem Elim.Pivot.reflexive {r : ℕ} (h : Elim.Pivot A r P) : P*A*P = P := by
  classical
  obtain ⟨f,g,h⟩ := h
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, P j k * (1 : Matrix I I K) k i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ Set.range f
      · obtain ⟨a,rfl⟩ := hk
        rw [h.onRow]
      · rw [h.offCol k hk,zero_mul,zero_mul]
    _ = _ := by simp [Matrix.one_apply]

theorem inner_rank (h : A*P*A = A) : A.rank ≤ P.rank := by
  calc
    A.rank = (A*P*A).rank := congrArg Matrix.rank h.symm
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem Elim.Pivot.dual_rank {r : ℕ} (h : Elim.Pivot A r P) : P.rank = r :=
  (Nat.le_antisymm (inner_rank h.reflexive) (inner_rank h.exact)).trans h.rank

theorem split_rank (h : P*A*P = P) :
    A.rank = P.rank + (A - A*P*A).rank := by
  let E := A*P*A
  let R := A-E
  have hE : E*P*E = E := by
    have he : E*P = A*P := by
      unfold E
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P, h]
    rw [he]
    change A*P*(A*P*A) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (fun M => M*A) he
  have hP : P*E*P = P := by
    unfold E
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h,h]
  have heq := Nat.le_antisymm (inner_rank hE) (inner_rank hP)
  have hR : P*R = 0 := by
    unfold R E
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, sub_self]
  have he : E.mulVecLin.range ≤ A.mulVecLin.range := by
    unfold E
    rw [Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hr : R.mulVecLin.range ≤ A.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    change (A-E) *ᵥ x ∈ _
    rw [Matrix.sub_mulVec]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ x) (he (LinearMap.mem_range_self _ x))
  have hi : E.mulVecLin.range ⊓ R.mulVecLin.range = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro z ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    change E *ᵥ x = z at hx
    change R *ᵥ y = z at hy
    calc
      z = E *ᵥ P *ᵥ z := by
        rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE]
      _ = 0 := by rw [← hy, Matrix.mulVec_mulVec y P, hR, Matrix.zero_mulVec, Matrix.mulVec_zero]
  change A.rank = P.rank + R.rank
  rw [← heq]
  refine Nat.le_antisymm ?_ ?_
  · calc
      A.rank = (E+R).rank := by rw [show E+R=A by unfold R; abel]
      _ ≤ _ := rank_sum_le _ _
  · unfold Matrix.rank
    rw [← Submodule.finrank_sup_add_finrank_inf_eq,hi,finrank_bot,add_zero]
    exact Submodule.finrank_mono (sup_le he hr)

variable [Fintype U] [Fintype V]

omit [Fintype U] in
theorem block_rank_zero (A : Matrix I J K) :
    (fromBlocks A (0 : Matrix I V K) (0 : Matrix U J K) (0 : Matrix U V K)).rank = A.rank := by
  classical
  let Z := fromBlocks A (0 : Matrix I V K) (0 : Matrix U J K) (0 : Matrix U V K)
  refine Nat.le_antisymm ?_ (rank_submatrix_le Z (Sum.inl : I → I ⊕ U) (Sum.inl : J → J ⊕ V))
  have he : Z = (fromRows 1 (0 : Matrix U I K)) * A * (fromCols 1 (0 : Matrix J V K)) := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul, fromRows_mul_fromCols]
    simp [Z]
  change Z.rank ≤ _
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem block_residual (B : Matrix I V K) (C : Matrix U J K) (D : Matrix U V K)
    (h : A*P*A = A) (hp : P*A*P = P) :
    (fromBlocks A B C D).rank = A.rank +
      (fromBlocks 0 (B - A*P*B) (C - C*P*A) (D - C*P*B)).rank := by
  let Z := fromBlocks P (0 : Matrix J U K) (0 : Matrix V I K) (0 : Matrix V U K)
  have hZ : Z * fromBlocks A B C D * Z = Z := by simp [Z, fromBlocks_multiply,hp]
  have ha := Nat.le_antisymm (inner_rank hp) (inner_rank h)
  have hz : Z.rank = A.rank := (block_rank_zero P).trans ha
  rw [split_rank hZ, hz]
  congr 2
  simp only [Z,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,h]
  ext i j
  cases i <;> cases j <;> simp

end Rank2
