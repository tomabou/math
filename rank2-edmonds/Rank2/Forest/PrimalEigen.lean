import Rank2.Forest.PrimalContract

/-! The common-eigenvector description of the output agrees exactly
with the live coordinates of a simultaneous splitting, even if the
dead columns of the stored matrices have unspecified entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Extension

variable {K L : Type} [Field K] [Field L] {m k : ℕ}
    {f : K →+* L} {U : Sq (Fin k) L} {hU : IsUnit U.det}
    {Z : Pack m k K} {x : Fin m → L} {t : Fin k → Fin m → L}
    {s : Spectrum (Fin k) K L}

def Represents (s : Spectrum (Fin k) K L) (Z : Pack m k K)
    (t : Fin k → Fin m → L) :=
  s.Valid (Matrix.of Z.1) ∧ ∀ j, s.Live (Matrix.of Z.1) j → ∀ i, s.See j (Matrix.of (Z.2 i)) (t j i)

theorem mulVec_basis (hi : IsUnit U.det) (w : Fin k → L) :
    U *ᵥ U⁻¹ *ᵥ w = w := by
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv U hi,one_mulVec]

theorem basis_ne (hi : IsUnit U.det) {w : Fin k → L} (hw : w ≠ 0) :
    U *ᵥ w ≠ 0 := by
  intro h
  have he := congrArg (fun v => U⁻¹ *ᵥ v) h
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul U hi,one_mulVec,mulVec_zero] at he
  exact hw he

theorem forward (A : Sq (Fin k) K) (w : Fin k → L) :
    (A.map f) *ᵥ U *ᵥ w = U *ᵥ ((splitting f U hU).φ A *ᵥ w) := by
  change (f.mapMatrix A) *ᵥ U *ᵥ w = U *ᵥ (U⁻¹ * f.mapMatrix A * U) *ᵥ w
  rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv U hU, Matrix.one_mul]

theorem backward (A : Sq (Fin k) K) (w : Fin k → L) :
    (splitting f U hU).φ A *ᵥ U⁻¹ *ᵥ w = U⁻¹ *ᵥ (A.map f) *ᵥ w := by
  change (U⁻¹ * f.mapMatrix A * U) *ᵥ U⁻¹ *ᵥ w = U⁻¹ *ᵥ (f.mapMatrix A) *ᵥ w
  rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc _ U,Matrix.mul_nonsing_inv U hU,
    Matrix.mul_one]

theorem eigen_at {j : Fin k} {A : Sq (Fin k) K} {y : L} (hs : s.See j A y) :
    s.φ A *ᵥ Pi.single j 1 = y • (Pi.single j 1 : Fin k → L) := by
  rw [mulVec_single_one]
  funext i
  change s.φ A i j = _
  rw [hs i,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split <;> simp

theorem Represents.decode (h : Represents (splitting f U hU) Z t)
    {j : Fin k} (hj : (splitting f U hU).Live (Matrix.of Z.1) j) :
    Decodes f Z (t j) := by
  let w := (Pi.single j 1 : Fin k → L)
  refine ⟨U *ᵥ w,basis_ne hU ?_,?_,fun i => ?_⟩
  · intro hz
    have he := congrFun hz j
    simp [w] at he
  · unfold w
    rw [forward (hU := hU),eigen_at (show (splitting f U hU).See j (Matrix.of Z.1) 1 from hj),one_smul]
  · unfold w
    rw [forward (hU := hU),eigen_at (h.2 j hj i),mulVec_smul]

theorem Represents.exists_decode (h : Represents (splitting f U hU) Z t) :
    ∃ x, Decodes f Z x := by
  obtain ⟨j,hj⟩ := h.1.ex
  exact ⟨_,h.decode hj⟩

theorem Represents.coordinate (h : Represents (splitting f U hU) Z t)
    (hx : Decodes f Z x) :
    ∃ j, (splitting f U hU).Live (Matrix.of Z.1) j ∧ x = t j := by
  obtain ⟨v,hv,hE,hX⟩ := hx
  let w := U⁻¹ *ᵥ v
  let s := splitting f U hU
  have hw : w ≠ 0 := by
    intro hz
    have he := mulVec_basis hU v
    change U *ᵥ w = v at he
    rw [hz,mulVec_zero] at he
    exact hv he.symm
  have hw' : s.φ (Matrix.of Z.1) *ᵥ w = w := by
    unfold s
    rw [show w = U⁻¹ *ᵥ v from rfl,backward,hE]
  have hl (j : Fin k) (hj : w j ≠ 0) : s.Live (Matrix.of Z.1) j := by
    refine (h.1.2 j).resolve_right fun hg => hj ?_
    have he := congrFun hw' j
    have h0 (l : Fin k) : s.φ (Matrix.of Z.1) j l = 0 := hg l
    simpa [Matrix.mulVec,dotProduct,h0] using he.symm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  refine ⟨j,hl j hj,?_⟩
  funext i
  have hX' : s.φ (Matrix.of (Z.2 i)) *ᵥ w = x i • w := by
    unfold s
    rw [show w = U⁻¹ *ᵥ v from rfl,backward,hX,mulVec_smul]
  apply mul_right_cancel₀ (show w j ≠ 0 from hj)
  calc
    _ = (s.φ (Matrix.of (Z.2 i)) *ᵥ w) j := (congrFun hX' j).symm
    _ = ∑ l, (if j = l then t l i else 0) * w l := by
      simp only [Matrix.mulVec,dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases he : w l = 0
      · simp [he]
      · exact congrArg (· * w l) (h.2 l (hl l he) i j)
    _ = t j i * w j := by simp

end Rank2.Primal

