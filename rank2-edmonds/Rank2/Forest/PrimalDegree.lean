import Rank2.Forest.PrimalGround
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Any decoded point lies in a single finite extension of degree at
most the side length of the output blocks. We only use the equations
in the certificate itself and do not assume that the ground field is
finite or perfect. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Module

variable {n p m k : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    {Z : Pack m k K} {x : Fin m → L}

theorem stable_span (i : Fin m) {w : Fin k → L}
    (he : ((Matrix.of (Z.2 i)).map (algebraMap K L)) *ᵥ w = x i • w)
    {z : L} (hz : z ∈ Submodule.span K (Set.range w)) :
    x i * z ∈ Submodule.span K (Set.range w) := by
  let V := Submodule.span K (Set.range w)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    have hv : x i * w j = ∑ l, (algebraMap K L) (Z.2 i j l) * w l :=
      (congrFun he j).symm
    rw [hv]
    exact V.sum_mem fun l _ => by
      rw [← Algebra.smul_def]
      exact V.smul_mem _ (Submodule.subset_span ⟨l,rfl⟩)
  | zero => simp
  | add z y _ _ hz hy =>
    rw [mul_add]
    exact V.add_mem hz hy
  | smul c z _ hz =>
    rw [mul_smul_comm]
    exact V.smul_mem c hz

theorem Decodes.finite (hx : Decodes (algebraMap K L) Z x) :
    ∃ E : IntermediateField K L, Module.Finite K E ∧ finrank K E ≤ k ∧ ∀ i, x i ∈ E := by
  obtain ⟨v,hv,_,he⟩ := hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let w := (v j)⁻¹ • v
  let V := Submodule.span K (Set.range w)
  have h₀ : w j = 1 := inv_mul_cancel₀ (show v j ≠ 0 from hj)
  have h₁ : (1 : L) ∈ V := Submodule.subset_span ⟨j,h₀⟩
  have hw (i : Fin m) : ((Matrix.of (Z.2 i)).map (algebraMap K L)) *ᵥ w = x i • w := by
    unfold w
    rw [mulVec_smul,he,smul_comm]
  let A := Algebra.adjoin K (Set.range x)
  have hA (z : L) (hz : z ∈ A) : ∀ y ∈ V, z*y ∈ V := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact fun _ hy => stable_span i (hw i) hy
    | algebraMap c =>
      intro y hy
      rw [← Algebra.smul_def]
      exact V.smul_mem c hy
    | add z z' _ _ hz hz' =>
      intro y hy
      rw [add_mul]
      exact V.add_mem (hz y hy) (hz' y hy)
    | mul z z' _ _ hz hz' =>
      intro y hy
      rw [mul_assoc]
      exact hz _ (hz' y hy)
  have hAV : A.toSubmodule ≤ V := by
    intro z hz
    simpa using hA z hz 1 h₁
  let _ : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range w)
  let hfin : Module.Finite K A := Submodule.finiteDimensional_of_le hAV
  let _ := Algebra.IsAlgebraic.of_finite K A
  let E := Algebra.IsAlgebraic.toIntermediateField A
  have hV : finrank K V ≤ k := (finrank_range_le_card (R := K) w).trans_eq (Fintype.card_fin _)
  exact ⟨E,hfin,(Submodule.finrank_mono hAV).trans hV,fun i =>
    (show x i ∈ A from Algebra.subset_adjoin ⟨i,rfl⟩)⟩

end Rank2.Primal

