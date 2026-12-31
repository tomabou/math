import Rank2.Fast.Separate
import Rank2.Fast.AvoidBound

/-! Time for the full row-separation algorithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}

theorem separation (hε : 0 < ε) : SeparateSpeed ε := by
  obtain ⟨a,D,P,hD,hp⟩ := avoidance 1 hε
  obtain ⟨Q,hQ⟩ := Rows.row_bits P
  refine ⟨a,32+D,Q,by positivity,fun d u v hd => ?_⟩
  obtain ⟨q,w,hq,hw⟩ := hp d u hd
  refine ⟨_,_,Rows.init_ok hq v (hQ u v),?_⟩
  let M := (width u:ℝ)^(1+ε)
  have hu : 1+(u:ℝ) ≤ M := by
    have he := growing (show 1 ≤ 1+ε by linarith) (show 0 < width u by unfold width; omega)
    exact le_trans (by simp [width]) he
  have h₁ : 3*(u:ℝ) ≤ (32+D)*M := by
    have hM : 0 ≤ M := by linarith
    linarith [mul_nonneg hD.le hM]
  have h₂ : 3 + (24*(u:ℝ)+w+2) ≤ (32+D)*M := by
    change (w:ℝ) ≤ D*M at hw
    linarith
  unfold Rows.work
  rw [show width v = 1+v by rfl]
  push_cast
  change _ ≤ (32+D)*M*(1+v)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) v)]

end Rank2.Fast

