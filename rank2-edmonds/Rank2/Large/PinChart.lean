import Rank2.Large.LocalImage

/-! Reading the selected labels from a pivot panel, and interpreting
both sides of elimination as charts of the range and of the kernel. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Elim Finset Submodule Module
variable {E I J K : Type} [Field K] [Fintype E] [Fintype I] [Fintype J]
    [DecidableEq E] [DecidableEq I]
    {A : Matrix E I K} {Q : Matrix I E K} {r : ℕ}
    {f : Fin r ↪ E} {u : Fin r ↪ I}

def pinSet (Q : Matrix I E K) : Finset I := by
  classical
  exact univ.filter fun i => Q.row i ≠ 0

omit [DecidableEq I] [DecidableEq E] in
theorem mem_pinSet (Q : Matrix I E K) (i : I) : i ∈ pinSet Q ↔ Q.row i ≠ 0 := by
  classical
  simp [pinSet]

omit [DecidableEq I] [DecidableEq E] in
theorem pinSet_iff (h : Pinned A Q f u) (i : I) : i ∈ pinSet Q ↔ i ∈ Set.range u := by
  rw [mem_pinSet]
  constructor
  · exact fun hn => by by_contra he; exact hn (funext (h.offRow _ he))
  · rintro ⟨j,rfl⟩ hz
    have he := congrFun (congrFun h.onCols j) j
    have hv : ∀ t, Q (u j) t = 0 := fun t => congrFun hz t
    simp [Matrix.mul_apply,hv] at he

omit [DecidableEq I] [DecidableEq E] in
theorem pinSet_card (h : Pivot A r Q) : (pinSet Q).card = r := by
  classical
  obtain ⟨f,u,h⟩ := h
  have he : pinSet Q = univ.image u := by ext i; simp [pinSet_iff h,Set.mem_range]
  rw [he,card_image_of_injective _ u.injective,card_univ,Fintype.card_fin]

omit [DecidableEq I] [DecidableEq E] in
theorem pinSet_span (h : Pivot A r Q) : space A (pinSet Q) = A.mulVecLin.range := by
  apply le_antisymm
  · exact (space_le ..).mpr (fun i _ => cols_range i)
  · have he : ∀ i ∉ pinSet Q, ∀ j, Q i j = 0 := by
      intro i hi j
      have hn : Q.row i = 0 := Classical.byContradiction (mt (mem_pinSet Q i).mpr hi)
      exact congrFun hn j
    rw [space_range]
    change _ ≤ (pick A (pinSet Q)).mulVecLin.range
    have hh := h.exact
    rw [on_rows_restrict A he,Matrix.mul_assoc] at hh
    conv_lhs => rw [← hh]
    exact mul_range _ _

omit [DecidableEq I] in
theorem pin_chart (h : Pivot A r Q) :
    Chart (1 - A*Q) (pinSet Qᵀ) A.mulVecLin.range := by
  obtain ⟨f,u,h⟩ := h
  constructor
  · rintro _ ⟨v,rfl⟩
    rw [mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec,h.exact,sub_self]
  · intro x i hi
    obtain ⟨j,rfl⟩ := (pinSet_iff h.transpose i).mp hi
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply]
    have he : ((A*Q) *ᵥ x) (f j) = x (f j) := by
      calc
        _ = ((1 : Matrix E E K) *ᵥ x) (f j) :=
          congrArg (fun a => dotProduct a x) (funext (h.onRow j))
        _ = _ := by rw [Matrix.one_mulVec]
    rw [he,sub_self]
  · intro x
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_sub_cancel,← Matrix.mulVec_mulVec]
    exact ⟨_,rfl⟩
  · intro x hx
    have he : Q *ᵥ x = 0 := by
      ext i
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ pinSet Qᵀ
      · rw [hx _ hj,mul_zero]
      · exact mul_eq_zero_of_left (h.offCol _ (mt (pinSet_iff h.transpose _).mpr hj) i) _
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,he,
      Matrix.mulVec_zero,sub_zero]

omit [DecidableEq E] in
theorem pin_kernel (h : Pivot A r Q) : Chart (Q*A) (pinSet Q)ᶜ (LinearMap.ker A.mulVecLin) := by
  obtain ⟨f,u,h⟩ := h
  constructor
  · intro x hx
    rw [LinearMap.mem_ker,mulVecLin_apply] at hx
    rw [← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  · intro x i hi
    have hn := mt (pinSet_iff h i).mpr (mem_compl.mp hi)
    rw [← Matrix.mulVec_mulVec]
    exact Finset.sum_eq_zero (fun j _ => mul_eq_zero_of_left (h.offRow i hn j) _)
  · intro x
    rw [LinearMap.mem_ker,mulVecLin_apply,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc,h.exact,sub_self]
  · intro x hx
    ext i
    have ht : ∀ j ∈ pinSet Q, (Q*A) i j = (1 : Matrix I I K) i j := by
      intro j hj
      obtain ⟨b,rfl⟩ := (pinSet_iff h j).mp hj
      have he := h.col_mul b (1 : Matrix I I K) i
      rwa [Matrix.one_mul] at he
    calc
      _ = ((1 : Matrix I I K) *ᵥ x) i := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ pinSet Q
        · exact congrArg (· * x j) (ht _ hj)
        · rw [hx j (mem_compl.mpr hj),mul_zero,mul_zero]
      _ = _ := by rw [Matrix.one_mulVec]

end Rank2.Large
