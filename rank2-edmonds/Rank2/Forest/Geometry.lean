import Rank2.Forest.Envelope

/-! Uniform bounds at the four rectangular shapes. In the intermediate
range the width d can be strictly below the right endpoint of its range.
We still use the same table and charge additional strips at that endpoint. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Stripe
open MM
open OAI.LinearAlgebra.MatrixExponent

variable {n k D w H : ℕ} {β x e ε : ℝ}

def Growth (β x e : ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n →
    ∃ w, Envelope n (side n β) (side n x) w (D*n) ∧ (w:ℝ) ≤ D*(n:ℝ)^e

theorem scaled (hg : Growth β x e) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ w, Envelope (k*n) (k*side n β) (k*side n x) w (C*n) ∧
        (w:ℝ) ≤ C*(n:ℝ)^e := by
  obtain ⟨D,hd,hh⟩ := hg
  let C := 229*k^3*D + (D+3*k)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n hn
  obtain ⟨w,hw,he⟩ := hh n hn
  have hq := hw.inflate hk
  have ht : D*n+3*k ≤ C*n := by
    have ha := Nat.le_mul_of_pos_right (3*k) hn
    unfold C
    rw [add_mul,add_mul]
    omega
  refine ⟨_,⟨hq.toFull.weaken le_rfl ht,hq.toBudget⟩,?_⟩
  have hD : ((229:ℝ)*k^3)*D ≤ C := by exact_mod_cast (Nat.le_add_right (229*k^3*D) (D+3*k))
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 229*k^3))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hD (by positivity)

theorem growth (hx : 0 ≤ x) (hb : x ≤ β) (hm : β ≤ 1) (he : 1+β ≤ e)
    (h₁ : Rectangle.U 1 β x < e) (h₂ : Rectangle.U x 1 β < e)
    (h₃ : Rectangle.U x β 1 < e) : Growth β x e := by
  have hb' := hx.trans hb
  obtain ⟨A,ha,ha'⟩ := as_boxes (MM.fast (by norm_num) hb' hx h₁)
  obtain ⟨B,hu,hu'⟩ := as_boxes (MM.fast hx (by norm_num) hb' h₂)
  obtain ⟨C,hc,hc'⟩ := as_boxes (MM.fast hx hb' (by norm_num) h₃)
  let D := A+B+C+100
  refine ⟨D,by unfold D; omega,?_⟩
  intro n hn
  have hxs := side_pos hn x
  have hbs := side_mono hn hb
  have hms : side n β ≤ n := by simpa using side_mono hn hm
  have hL := Budget.of_sizes hxs hbs hms
  let v := ⌊(A:ℝ)*(n:ℝ)^e⌋₊ + ⌊(B:ℝ)*(n:ℝ)^e⌋₊ + ⌊(C:ℝ)*(n:ℝ)^e⌋₊
  have ht := ha' n hn
  have ht' := hu' n hn
  have ht'' := hc' n hn
  rw [side_one] at ht ht' ht''
  have hw := complete (w := v) (H := D*n)
    (ht.weaken (by unfold v; omega) (Nat.mul_le_mul_right _ (by unfold D; omega)))
    (ht'.weaken (by unfold v; omega) (Nat.mul_le_mul_right _ (by unfold D; omega)))
    (ht''.weaken (by unfold v; omega) (Nat.mul_le_mul_right _ (by unfold D; omega))) hL
  have hv : n * side n β ≤ v+24*(n * side n β) := by omega
  refine ⟨_,⟨hw,hL.pos.trans_le hv,hL.large.trans hv,hL.middle.trans hv,hL.narrow.trans hv,
    hv,hL.left.trans hv,hL.right.trans hv⟩,?_⟩
  have hL' := area_hi hn (by norm_num : (0:ℝ) ≤ 1) hb' he
  rw [side_one] at hL'
  have hne := Real.rpow_nonneg (Nat.cast_nonneg n) e
  have hf (u : ℕ) : (⌊(u:ℝ)*(n:ℝ)^e⌋₊:ℝ) ≤ u*(n:ℝ)^e := Nat.floor_le (by positivity)
  unfold D v
  push_cast
  linarith [hf A,hf B,hf C]

end Rank2.Forest.Stripe
