import Rank2.Prime.TaylorMat

/-! Formal straight lines are regular at their origin. Compute the first two transfer coefficients using the resolvent equation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil Matrix
open scoped PowerSeries

variable {K : Type} [Field K] {a b c d e f : K}
  {I J T : Type} {m : ℕ}

open PowerSeries

variable {I : Type} [Fintype I] [DecidableEq I]

theorem formal_resolver (A B : Matrix I I K) :
    ∃ S, Resolves (A.map (inc K)) (ind K • B.map (inc K)) S ∧ TM S 0 B (B*A*B) := by
  let T := (X : K⟦X⟧) • B.map PowerSeries.C
  let U := 1-A.map PowerSeries.C*T
  have ht : T.map (constantCoeff (R := K)) = 0 := by
    ext i j
    simp [T]
  have hu : (constantCoeff (R := K)).mapMatrix U = 1 := by
    rw [show U = 1-A.map PowerSeries.C*T from rfl,map_sub,map_one,map_mul,
      RingHom.mapMatrix_apply _ T,ht,Matrix.mul_zero,sub_zero]
  have hv : IsUnit U.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,hu,Matrix.det_one]
    exact isUnit_one
  have hT : T.map (emb K) = ind K • B.map (inc K) := by
    ext i j
    simp [T,ind,inc]
  have hU : U.map (emb K) = 1-A.map (inc K)*(ind K • B.map (inc K)) := by
    rw [show U = 1-A.map PowerSeries.C*T from rfl,← RingHom.mapMatrix_apply,
      map_sub,map_one,map_mul,RingHom.mapMatrix_apply _ T,hT]
    rfl
  let W := (U⁻¹).map (emb K)
  have hw : (1-A.map (inc K)*(ind K • B.map (inc K)))*W=1 := by
    rw [←hU]
    unfold W
    rw [←Matrix.map_mul,Matrix.mul_nonsing_inv _ hv,Matrix.map_one _ (map_zero _) (map_one _)]
  have hr := of_regular (show regular (A.map (inc K)) (ind K • B.map (inc K)) from
    isUnit_of_mul_isUnit_left (hw.symm ▸ isUnit_one : IsUnit _))
  refine ⟨_,hr,?_⟩
  have he : res (A.map (inc K)) (ind K • B.map (inc K)) = (T*U⁻¹).map (emb K) := by
    rw [res,Matrix.inv_eq_right_inv hw,Matrix.map_mul,hT]
  obtain ⟨D,E,F,h⟩ := TM.exists_series (T*U⁻¹)
  rw [←he] at h
  have hT' := TM.var B
  have hx := hT'.add ((hT'.mul_right A).mul h)
  rw [hr.left] at hx
  obtain ⟨hd,he,hf⟩ := h.unique hx
  simp at hd
  simp [hd] at he
  simp [he] at hf
  rwa [hd,he,hf] at h

end Rank2.Prime
