import Rank2.Large.BlockAction

/-! Choice of thin generators by two nested sets of pivots.
The second pivot set is maintained online. The first set can be
recomputed from small group restrictions to the second set. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module Finset
variable {T I U K : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T]
  {P M : Matrix T T K} {J D : Finset T} {A : Matrix I T K}
  {V V₀ : Submodule K (T → K)}

theorem Seen.pick_range (h : Seen J Aᵀ.mulVecLin.range) :
    (pick A J).mulVecLin.range = A.mulVecLin.range := by
  apply eq_of_le_of_finrank_eq
  · rw [← pick_eq]
    exact mul_range _ _
  · change (pick A J).rank = A.rank
    rw [← Matrix.rank_transpose,← pick_eq,Matrix.transpose_mul,Matrix.transpose_transpose,
      h.rank le_rfl,Matrix.rank_transpose]

theorem Seen.pick_span (h : Seen J Aᵀ.mulVecLin.range) (x : T → K) :
    ∃ y : J → K, pick A J *ᵥ y = A *ᵥ x := by
  have hh : A *ᵥ x ∈ (pick A J).mulVecLin.range := by rw [h.pick_range]; exact ⟨x,rfl⟩
  exact hh

omit [DecidableEq T] in
theorem Chart.closed (h : Chart P D V₀) (hv : V₀ ≤ V) (x : T → K)
    (hx : x ∈ V) : P *ᵥ x ∈ V := by
  have he := Submodule.sub_mem V hx (hv (h.carry x))
  rwa [sub_sub_cancel] at he

omit [DecidableEq T] in
theorem Chart.keep (h : Chart P D V₀) (hv : V₀ ≤ V) (ha : Aᵀ.mulVecLin.range ≤ V) :
    (A * Pᵀ)ᵀ.mulVecLin.range ≤ V := by
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rintro _ ⟨x,rfl⟩
  rw [mulVecLin_apply,← mulVec_mulVec]
  exact h.closed hv _ (ha ⟨x,rfl⟩)

theorem Chart.free_seen (h : Chart P D V₀) (hv : V₀ ≤ V)
    (hs : Seen J V) (ha : Aᵀ.mulVecLin.range ≤ V) :
    Seen (J \ D) (A * Pᵀ)ᵀ.mulVecLin.range := by
  intro x hx hzero
  apply hs _ (h.keep hv ha hx)
  intro j hj
  by_cases hd : j ∈ D
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose] at hx
    obtain ⟨y,rfl⟩ := hx
    rw [mulVecLin_apply,← mulVec_mulVec]
    exact h.clear _ _ hd
  · exact hzero _ (mem_sdiff.mpr ⟨hj,hd⟩)

theorem Chart.compress (h : Chart P D V₀) (hv : V₀ ≤ V)
    (hs : Seen J V) (ha : Aᵀ.mulVecLin.range ≤ V) {x : T → K}
    (hx : x ∈ Pᵀ.mulVecLin.range) :
    ∃ y : (J \ D : Finset T) → K, A *ᵥ (pick Pᵀ (J \ D) *ᵥ y) = A *ᵥ x := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨y,hy⟩ := (h.free_seen hv hs ha).pick_span z
  rw [← pick_eq,Matrix.mul_assoc, pick_eq,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at hy
  exact ⟨y,hy⟩

theorem selected_width (hp : Chart P D V₀) (hm : Chart M J V) (h : D ⊆ J)
    (hv : V ≤ V₀ ⊔ Aᵀ.mulVecLin.range) : (J \ D).card ≤ Fintype.card I := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq V₀ Aᵀ.mulVecLin.range
  have hl := Submodule.finrank_mono hv
  have hu : finrank K Aᵀ.mulVecLin.range ≤ Fintype.card I := Matrix.rank_le_card_width _
  rw [hm.dim] at hl
  rw [hp.dim] at he
  rw [card_sdiff_of_subset h]
  omega

omit [DecidableEq T] in
theorem Chart.residual_seen (h : Chart P D V₀) (hv : V₀ ≤ V)
    (hs : Seen J V) (ha : Aᵀ.mulVecLin.range ≤ V) :
    Seen J (A*Pᵀ)ᵀ.mulVecLin.range := hs.smaller (h.keep hv ha)

end Rank2.Large
