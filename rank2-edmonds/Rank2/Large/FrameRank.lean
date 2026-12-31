import Rank2.Large.Selected
import Rank2.Large.Project

/-! Restriction to selected rows or columns preserves rank, and a
pseudoinverse computed in those coordinates lifts back to the original
ambient space. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module Elim
variable {E I K U : Type} [Field K] [Fintype E] [Fintype I] [Fintype U]
  [DecidableEq E] [DecidableEq I] {J : Finset E} {D : Finset I}
  {V : Submodule K (E → K)} {A : Matrix E I K}

omit [DecidableEq E] [Fintype E] in
theorem Seen.smaller (h : Seen J V) {U : Submodule K (E → K)} (hu : U ≤ V) :
    Seen J U := fun x hx => h x (hu hx)

omit [DecidableEq I] in
theorem Seen.rank (h : Seen J V) (ha : A.mulVecLin.range ≤ V) :
    (axes K J * A).rank = A.rank := by
  have hz : A.mulVecLin.range ⊓ LinearMap.ker (axes K J).mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact (mem_bot _).mpr (h x (ha hx.1) ((zero_on J x).mp hx.2))
  have hd := dim_map (axes K J).mulVecLin A.mulVecLin.range
  rw [hz,finrank_bot,Nat.add_zero] at hd
  change finrank K (axes K J * A).mulVecLin.range = _
  rw [mulVecLin_mul,LinearMap.range_comp]
  exact hd

omit [DecidableEq I] [Fintype I] in
theorem Seen.eq (h : Seen J V) {A B : Matrix E I K}
    (ha : ∀ j, A.col j ∈ V) (hb : ∀ j, B.col j ∈ V)
    (he : axes K J * A = axes K J * B) : A = B := by
  rw [axes_mul,axes_mul] at he
  ext i j
  have hz : A.col j - B.col j = 0 :=
    h _ (Submodule.sub_mem _ (ha j) (hb j)) fun k hk =>
      sub_eq_zero.mpr (congrFun (congrFun he ⟨k,hk⟩) j)
  exact congrFun (sub_eq_zero.mp hz) i

omit [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E] in
theorem cols_range {A : Matrix E I K} [Fintype I] (j : I) :
    A.col j ∈ A.mulVecLin.range := by
  rw [Matrix.range_mulVecLin]
  exact subset_span ⟨j,rfl⟩

omit [DecidableEq I] [DecidableEq E] [Fintype E] in
theorem mul_range (A : Matrix E I K) (B : Matrix I U K) :
    (A*B).mulVecLin.range ≤ A.mulVecLin.range := by
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem seen_both (hl : Seen J A.mulVecLin.range) (hr : Seen D Aᵀ.mulVecLin.range) :
    (axes K J * A * (axes K D)ᵀ).rank = A.rank := by
  have hh := hr.rank (mul_range Aᵀ (axes K J)ᵀ)
  rw [← hl.rank (A := A) le_rfl,← Matrix.rank_transpose (axes K J*A),
    ← Matrix.rank_transpose (_ * (axes K D)ᵀ)]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hh

theorem seen_lift (hl : Seen J A.mulVecLin.range) (hr : Seen D Aᵀ.mulVecLin.range)
    {Q : Matrix D J K}
    (hq : let X := axes K J*A*(axes K D)ᵀ; X*Q*X = X) :
    A * ((axes K D)ᵀ*Q*axes K J) * A = A := by
  let B := A * ((axes K D)ᵀ*Q*axes K J) * A
  have hleft : B.mulVecLin.range ≤ A.mulVecLin.range := by
    unfold B
    rw [Matrix.mul_assoc A]
    exact mul_range _ _
  have hright : Bᵀ.mulVecLin.range ≤ Aᵀ.mulVecLin.range := by
    unfold B
    rw [Matrix.transpose_mul]
    exact mul_range _ _
  have he : axes K J*B*(axes K D)ᵀ = axes K J*A*(axes K D)ᵀ := by
    unfold B
    simpa only [Matrix.mul_assoc] using hq
  have hf : (axes K J * B)ᵀ = (axes K J*A)ᵀ := by
    apply hr.eq
    · rw [Matrix.transpose_mul]
      exact fun i => hright (mul_range _ _ (cols_range i))
    · rw [Matrix.transpose_mul]
      exact fun i => mul_range _ _ (cols_range i)
    · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using
        congrArg Matrix.transpose he
  exact hl.eq (fun i => hleft (cols_range i)) (fun i => cols_range i)
    (Matrix.transpose_injective hf)

omit [DecidableEq I] in
theorem Chart.rectangular {P : Matrix E E K} (h : Chart P J V)
    {B : Matrix E I K} {Q : Matrix I J K}
    (hb : B.mulVecLin.range ≤ V) (hi : axes K J * B * Q = 1) :
    P = 1 - B * Q * axes K J := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let y : E → K := Pi.single i 1
  let z := B *ᵥ Q *ᵥ axes K J *ᵥ y
  have hz : z ∈ V := hb ⟨_,rfl⟩
  have he : axes K J *ᵥ (y-z) = 0 := by
    unfold z
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec _ _ B,Matrix.mulVec_mulVec _ _ Q,
      hi,Matrix.one_mulVec,sub_self]
  have hv := h.fixes _ ((zero_on J _).mp he)
  rw [mulVec_sub,h.kills _ hz,sub_zero] at hv
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact hv

end Rank2.Large
