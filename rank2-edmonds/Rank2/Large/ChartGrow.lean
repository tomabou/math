import Rank2.Large.PinChart

/-! A whole small panel of additional constraints is treated by one
elimination. Only the pivot columns, measured modulo old constraints,
must be sent to the large dictionaries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Chart
open Matrix Submodule Finset Module Elim

variable {E I K : Type} [Field K] [Fintype E] [Fintype I] [DecidableEq E]
    {P M : Matrix E E K} {V : Submodule K (E → K)} {J D : Finset E}
    {A : Matrix E I K} {Q : Matrix I E K} {r : ℕ}

omit [DecidableEq E] in
theorem residue_le (h : Chart P J V) :
    (P*A).mulVecLin.range ≤ V ⊔ A.mulVecLin.range := by
  rintro _ ⟨x,rfl⟩
  rw [mulVecLin_apply,← Matrix.mulVec_mulVec]
  exact h.closed le_sup_left _ (Submodule.mem_sup_right ⟨x,rfl⟩)

theorem suppress (h : Chart P J V) (hm : Chart M D (P*A).mulVecLin.range) :
    Chart (M*P) (J ∪ D) (V ⊔ A.mulVecLin.range) := by
  constructor
  · have hx : V ⊔ A.mulVecLin.range ≤ LinearMap.ker (M*P).mulVecLin := by
      apply sup_le
      · intro x hx
        rw [LinearMap.mem_ker,mulVecLin_apply,← Matrix.mulVec_mulVec,h.kills _ hx,Matrix.mulVec_zero]
      · rintro _ ⟨x,rfl⟩
        rw [LinearMap.mem_ker,mulVecLin_apply,← Matrix.mulVec_mulVec,mulVecLin_apply,
          Matrix.mulVec_mulVec x P A,hm.kills _ (show (P*A) *ᵥ x ∈ _ from ⟨x,rfl⟩)]
    exact fun _ hu => hx hu
  · intro x j hj
    rw [← Matrix.mulVec_mulVec]
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨y,hy⟩ := hm.carry (P *ᵥ x)
      rw [mulVecLin_apply,← Matrix.mulVec_mulVec] at hy
      have he := congrFun hy j
      rw [Pi.sub_apply,h.clear _ _ hj,h.clear _ _ hj,zero_sub] at he
      exact neg_eq_zero.mp he.symm
    · exact hm.clear _ _ hj
  · intro x
    rw [← Matrix.mulVec_mulVec]
    have hh := Submodule.add_mem _ (show x - P *ᵥ x ∈ V ⊔ A.mulVecLin.range from
      Submodule.mem_sup_left (h.carry _)) (h.residue_le (hm.carry (P *ᵥ x)))
    rwa [sub_add_sub_cancel] at hh
  · intro x hx
    rw [← Matrix.mulVec_mulVec,h.fixes x (fun i hi => hx i (mem_union_left _ hi)),
      hm.fixes x (fun i hi => hx i (mem_union_right _ hi))]

theorem progress (h : Chart P J V) (hp : Pivot (P*A) r Q) :
    Chart ((1 - (P*A)*Q)*P) (J ∪ pinSet Qᵀ) (V ⊔ A.mulVecLin.range) :=
  h.suppress (pin_chart hp)

omit [DecidableEq E] in
theorem width_gain (h : Chart P J V) :
    finrank K (V ⊔ A.mulVecLin.range : Submodule K (E → K)) = finrank K V + (P*A).rank := by
  have hh := dim_map P.mulVecLin (V ⊔ A.mulVecLin.range : Submodule K (E → K))
  have hz : V.map P.mulVecLin = ⊥ := by
    rw [← h.kernel]
    exact bot_unique (Submodule.map_le_iff_le_comap.mpr le_rfl)
  rw [h.kernel,inf_eq_right.mpr le_sup_left,Submodule.map_sup,hz,bot_sup_eq,← LinearMap.range_comp,
    ← Matrix.mulVecLin_mul] at hh
  exact hh.symm.trans (Nat.add_comm ..)

omit [DecidableEq E] in
theorem chosen (h : Chart P J V) (hp : Pivot (P*A) r Q) :
    V ⊔ space A (pinSet Q) = V ⊔ A.mulVecLin.range := by
  apply eq_of_le_of_finrank_eq
  · exact sup_le_sup_left (show space A (pinSet Q) ≤ A.mulVecLin.range from
      (space_le ..).mpr (fun i _ => cols_range i)) _
  · rw [space_range,h.width_gain,h.width_gain]
    change _ + (P * pick A (pinSet Q)).rank = _
    have hh := pinSet_span hp
    rw [space_map,space_range,← LinearMap.range_comp,← Matrix.mulVecLin_mul] at hh
    exact congrArg (fun X : Submodule K (E → K) => finrank K V + finrank K X) hh

end Rank2.Large.Chart
