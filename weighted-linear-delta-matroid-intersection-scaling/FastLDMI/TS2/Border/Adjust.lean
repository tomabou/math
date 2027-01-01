import FastLDMI.TS2.Launch.Input

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Border

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {J : Finset V}
    {B Q : Matrix V V K} {f r z : V → K} {u : K}

theorem outside (b : Borderless (· ∈ J) Q) (e : Supp J z) :
    Supp J (Q *ᵥ z) := by
  intro i h
  apply sum_eq_zero
  intro j _
  by_cases a : Q i j = 0
  · simp [a]
  rw [e j (fun k => h ((b a).mpr k)),mul_zero]

theorem inside (b : Borderless (· ∈ J) Q) (e : ∀ i ∈ J, f i = r i) :
    ∀ i ∈ J, (Q *ᵥ f) i = (Q *ᵥ r) i := by
  intro i h
  apply sum_congr rfl
  intro j _
  by_cases a : Q i j = 0
  · simp [a]
  rw [e j ((b a).mp h)]

theorem translate (a : IsUnit Q.det) (b : Borderless (· ∈ J) Q)
    (p : KernelTest B J f r) :
    KernelTest (Q * B * Qᵀ) J (Q *ᵥ f) (Q *ᵥ r) := by
  intro z x y t l m n
  have w := inside b.inv n
  simp only [mulVec_mulVec,nonsing_inv_mul _ a,← Matrix.mul_assoc,one_mul,
    mulVec_add,mulVec_smul,one_mulVec] at w
  have c : Borderless (· ∈ J) Qᵀ :=
    fun {_ _} k => (b (show Q _ _ ≠ 0 from k)).symm
  obtain ⟨e,s,k⟩ := p (Qᵀ *ᵥ z) x y (outside c t)
    (by rw [dotProduct_mulVec,vecMul_transpose]; exact l)
    (by rw [dotProduct_mulVec,vecMul_transpose]; exact m)
    (by simp only [mulVec_mulVec]; exact w)
  refine ⟨?_,s,k⟩
  have h := congrArg (fun v => Qᵀ⁻¹ *ᵥ v) e
  simpa only [mulVec_mulVec,nonsing_inv_mul _ (show IsUnit Qᵀ.det by rw [det_transpose];exact a),
    one_mulVec,mulVec_zero] using h

theorem congruent (a : IsUnit Q.det) (b : Borderless (· ∈ J) Q) :
    KernelTest (Q * B * Qᵀ) J (Q *ᵥ f) (Q *ᵥ r) ↔ KernelTest B J f r := by
  refine ⟨fun p => ?_,translate a b⟩
  have h := translate (isUnit_nonsing_inv_det _ a) b.inv p
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ a,one_mul,
    Matrix.mul_assoc,← transpose_mul,nonsing_inv_mul _ a,transpose_one,mul_one,
    mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ a,one_mulVec,one_mulVec] at h

end Border

end
end FastLDMI.TS2
