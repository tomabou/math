import Rank2.Prime.ParityPairs

/-! A leaf reads just one off-diagonal entry of its alternating two-by-two panel.
The test is valid even when the witness coordinate is zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I B K : Type} [Field K] [DecidableEq I]
    {H : Matrix (I × Fin 2) (I × Fin 2) K} {X : Matrix B B K}
    {U : Matrix B (I × Fin 2) K} {s : I → Bool} {c : I → K}
    [Fintype I]

theorem det_by_kernel {T : Type} [Fintype T] [DecidableEq T] {M : Matrix T T K}
    (h : ∀ v, M *ᵥ v = 0 → v = 0) : M.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det M).mp
    (mulVec_injective_iff_isUnit.mp
      (show Function.Injective M.mulVecLin from LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))))

theorem skew_unit {x : I → K} (hx : ∀ i, x i ≠ 0) : (skew x).det ≠ 0 := by
  apply det_by_kernel
  intro v hv
  funext ⟨i,j⟩
  have h₀ := congrFun hv (i,0)
  have h₁ := congrFun hv (i,1)
  simp [skew_vec,hx] at h₀ h₁
  fin_cases j
  · exact h₁
  · exact h₀

omit [DecidableEq I] in
theorem Alt.entry (h : Alt H) (i : I) (k l : Fin 2) :
    H (i,k) (i,l) = cell (H (i,0) (i,1)) k l := by
  fin_cases k <;> fin_cases l <;> simp [cell,h.zero]
  exact h.flip _ _

theorem atom [Subsingleton I] (ha : Alt H) (hs : ∀ i, s i = true ↔ H (i,0) (i,1) ≠ 0)
    (c : I → K) : (packet H s c).det ≠ 0 := by
  let x := fun i => if s i then H (i,0) (i,1) else 1
  have he : packet H s c = skew x := by
    ext ⟨i,k⟩ ⟨j,l⟩ : 1
    obtain rfl := Subsingleton.elim i j
    rw [packet_at,ha.entry]
    by_cases hi : s i = true
    · simp [x,dummy,skew,dyad,hi]
      simp [cell]
    · have hh := not_not.mp (mt (hs i).mpr hi)
      simp [x,dummy,skew,dyad,hi,hh,cell]
  rw [he]
  refine skew_unit fun i => ?_
  unfold x
  split
  · exact (hs i).mp ‹_›
  · exact one_ne_zero

end Rank2.Parity

