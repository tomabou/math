import Rank2.UniformElim.Ordered

/-! Explicit linear combinations of the selected rows and columns in each
prefix. The selected row count is bounded by the original column count. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open Matrix

variable {K : Type} [Field K] {h w r : ℕ} {M : Matrix (Fin h) (Fin w) K}
  {P : Matrix (Fin w) (Fin h) K} {u : Fin h → Bool} {v : Fin w → Bool}

theorem Selected.pivot (h : Selected M r P u v) : Elim.Pivot M r P := by
  obtain ⟨f,g,h,_,_⟩ := h
  exact ⟨f,g,h⟩

theorem Selected.rows_card (hs : Selected M r P u v) :
    (Finset.univ.filter fun i => u i).card = r := by
  obtain ⟨f,_,_,hf,_⟩ := hs
  have he : (Finset.univ.filter fun i => u i) = Finset.univ.image f := by
    ext i
    simp [hf, Set.mem_range]
  rw [he, Finset.card_image_of_injective _ f.injective]
  simp

theorem Selected.cols_card (hs : Selected M r P u v) :
    (Finset.univ.filter fun j => v j).card = r := by
  obtain ⟨_,g,_,_,hg⟩ := hs
  have he : (Finset.univ.filter fun j => v j) = Finset.univ.image g := by
    ext j
    simp [hg, Set.mem_range]
  rw [he, Finset.card_image_of_injective _ g.injective]
  simp

theorem Selected.transpose (hs : Selected M r P u v) :
    Selected Mᵀ r Pᵀ v u := by
  obtain ⟨f,g,hf,hu,hv⟩ := hs
  exact ⟨g,f,hf.transpose,hv,hu⟩

theorem Priority.row_eq (hp : Priority M P) (hs : Selected M r P u v) (i : Fin h) (j : Fin w) :
    M i j = ∑ a, if a ≤ i ∧ u a = true then (M*P) i a * M a j else 0 := by
  calc
    _ = (M*P*M) i j := by rw [hs.pivot.exact]
    _ = _ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      split
      · rfl
      · rename_i ht
        by_cases ha : a ≤ i
        · obtain ⟨f,_,hf,hu,_⟩ := hs
          have hz := hf.offCol a (fun z => ht ⟨ha,(hu a).mpr z⟩)
          simp [Matrix.mul_apply,hz]
        · rw [hp.rows i a (lt_of_not_ge ha), zero_mul]

theorem Priority.col_eq (hp : Priority M P) (hs : Selected M r P u v) (i : Fin h) (j : Fin w) :
    M i j = ∑ a, if a ≤ j ∧ v a = true then (P*M) a j * M i a else 0 := by
  simpa only [← Matrix.transpose_mul, Matrix.transpose_apply] using
    hp.transpose.row_eq hs.transpose j i

theorem Priority.row_mem {ι : Type} (hp : Priority M P) (hs : Selected M r P u v)
    (i : Fin h) (z : ι → Fin w) (U : Submodule K (ι → K))
    (hu : ∀ a, a ≤ i → u a = true → (fun k => M a (z k)) ∈ U) :
    (fun k => M i (z k)) ∈ U := by
  have he : (fun k => M i (z k)) = ∑ a,
      if a ≤ i ∧ u a = true then (M*P) i a • (fun k => M a (z k)) else 0 := by
    funext k
    rw [Finset.sum_apply]
    simpa only [ite_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hp.row_eq hs i (z k)
  rw [he]
  apply U.sum_mem
  intro a _
  split
  · rename_i ha
    exact U.smul_mem _ (hu a ha.1 ha.2)
  · exact U.zero_mem

theorem Priority.col_mem {ι : Type} (hp : Priority M P) (hs : Selected M r P u v)
    (j : Fin w) (z : ι → Fin h) (U : Submodule K (ι → K))
    (hv : ∀ a, a ≤ j → v a = true → (fun k => M (z k) a) ∈ U) :
    (fun k => M (z k) j) ∈ U :=
  hp.transpose.row_mem hs.transpose j z U hv

end Rank2.UniformElim
