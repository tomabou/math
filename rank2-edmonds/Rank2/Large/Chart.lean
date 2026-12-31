import Rank2.Large.Quotient

/-! Canonical residual projections for growing spans of columns.
Their pivot positions are monotone. A column that already vanishes
requires no update. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Submodule Module Finset
variable {E K : Type} [Field K] [Fintype E] [DecidableEq E]
  {P : Matrix E E K} {J : Finset E} {V : Submodule K (E → K)} {x : E → K} {j : E}

def Seen (J : Finset E) (V : Submodule K (E → K)) :=
  ∀ x ∈ V, (∀ j ∈ J, x j = 0) → x = 0

structure Chart (P : Matrix E E K) (J : Finset E) (V : Submodule K (E → K)) : Prop where
  kills : ∀ x ∈ V, P *ᵥ x = 0
  clear : ∀ x j, j ∈ J → (P *ᵥ x) j = 0
  carry : ∀ x, x - P *ᵥ x ∈ V
  fixes : ∀ x, (∀ j ∈ J, x j = 0) → P *ᵥ x = x

def into (v : E → K) (j : E) := (-(v j)⁻¹) • v

def revise (P : Matrix E E K) (x : E → K) (j : E) :=
  P + vecMulVec (into (P *ᵥ x) j) (P.row j)

omit [DecidableEq E] in
theorem revise_vec (P : Matrix E E K) (x : E → K) (j : E) (y : E → K) :
    revise P x j *ᵥ y = P *ᵥ y - ((P *ᵥ y) j / (P *ᵥ x) j) • P *ᵥ x := by
  rw [revise,Matrix.add_mulVec,vecMulVec_mulVec]
  ext i
  simp only [into,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,op_smul_eq_mul,smul_eq_mul]
  change (P *ᵥ y) i + (-((P *ᵥ x) j)⁻¹ * (P *ᵥ x) i) * (P *ᵥ y) j = _
  rw [div_eq_mul_inv]
  ring

omit [DecidableEq E] in
theorem layout {L : Type} (P : Matrix E E K)
    (x : E → K) (j : E) (A : Matrix E L K) :
    revise P x j * A = P*A + vecMulVec (into (P *ᵥ x) j) ((P*A).row j) := by
  rw [revise,Matrix.add_mul,vecMulVec_mul]
  rfl

namespace Chart

theorem initial (K : Type) [Field K] (E : Type) [Fintype E] [DecidableEq E] :
    Chart (1 : Matrix E E K) ∅ ⊥ := by
  constructor <;> simp

omit [DecidableEq E] in
theorem iff_zero (h : Chart P J V) (x : E → K) : P *ᵥ x = 0 ↔ x ∈ V := by
  refine ⟨?_,h.kills x⟩
  intro hx
  simpa [hx] using h.carry x

omit [DecidableEq E] in
theorem kernel (h : Chart P J V) : LinearMap.ker P.mulVecLin = V := by
  ext x; exact h.iff_zero x

omit [DecidableEq E] in
theorem seen (h : Chart P J V) : Seen J V :=
  fun x hx hz => (h.fixes x hz).symm.trans (h.kills x hx)

omit [DecidableEq E] in
theorem idempotent (h : Chart P J V) (x : E → K) : P *ᵥ P *ᵥ x = P *ᵥ x :=
  h.fixes _ (h.clear x)

omit [DecidableEq E] in
theorem absorb {P' : Matrix E E K} {J' : Finset E} {V' : Submodule K (E → K)}
    (h : Chart P J V) (h' : Chart P' J' V') (hle : V ≤ V') (x : E → K) :
    P' *ᵥ P *ᵥ x = P' *ᵥ x := by
  have hv := h'.kills _ (hle (h.carry x))
  rw [mulVec_sub,sub_eq_zero] at hv
  exact hv.symm

omit [DecidableEq E] in
theorem unchanged (h : Chart P J V) (hz : P *ᵥ x = 0) :
    Chart P J (V ⊔ K ∙ x) := by
  have hle : K ∙ x ≤ V := by rw [span_singleton_le_iff_mem]; exact (h.iff_zero x).mp hz
  rw [sup_eq_left.mpr hle]
  exact h

theorem step (h : Chart P J V) (hj : (P *ᵥ x) j ≠ 0) :
    Chart (revise P x j) (insert j J) (V ⊔ K ∙ x) := by
  constructor
  · have he : V ⊔ K ∙ x ≤ LinearMap.ker (revise P x j).mulVecLin := by
      apply sup_le
      · intro y hy
        rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,revise_vec,h.kills y hy]
        simp
      · rw [span_singleton_le_iff_mem,LinearMap.mem_ker,Matrix.mulVecLin_apply,
          revise_vec,div_self hj,one_smul,sub_self]
    exact fun _ hy => he hy
  · intro y k hk
    rw [revise_vec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases mem_insert.mp hk with rfl|hk
    · rw [div_mul_cancel₀ _ hj,sub_self]
    · rw [h.clear y k hk,h.clear x k hk,mul_zero,sub_self]
  · intro y
    have hx : P *ᵥ x ∈ V ⊔ K ∙ x := by
      have ha : x ∈ V ⊔ K ∙ x := mem_sup_right (mem_span_singleton_self x)
      have hb : x - P *ᵥ x ∈ V ⊔ K ∙ x := mem_sup_left (h.carry x)
      simpa using Submodule.sub_mem _ ha hb
    rw [revise_vec,sub_sub_eq_add_sub,add_sub_right_comm]
    exact Submodule.add_mem _ (mem_sup_left (h.carry y)) (Submodule.smul_mem _ _ hx)
  · intro y hy
    have hy' : P *ᵥ y = y := h.fixes y (fun k hk => hy k (mem_insert_of_mem hk))
    rw [revise_vec,hy',hy j (mem_insert_self ..)]
    simp

end Chart

end Rank2.Large
