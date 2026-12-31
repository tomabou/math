import Rank2.OnlineExtension.Route

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- A common budget, even when the entire alphabet is produced without
an extension. Only the last term of the local budget uses the tower. -/
theorem total_le (C r d m w : ℕ) (hd : 0 < d) :
    total C r d m w ≤ (C+9000)*(d+m^2+w)*limit d^(r+4) := by
  let S := d+m^2+w
  let L := limit d
  let R := L^(r+4)
  have hs : 1 ≤ S := by unfold S;omega
  have hl : 1 ≤ L := by unfold L limit;omega
  have hr : 1 ≤ R := by unfold R;exact Nat.one_le_pow _ _ hl
  have h₁ : L ≤ R := by
    simpa [R] using Nat.pow_le_pow_right hl (show 1 ≤ r+4 by omega)
  have h₂ : L^4 ≤ R := Nat.pow_le_pow_right hl (by omega)
  have h₃ : L^r ≤ R := Nat.pow_le_pow_right hl (by omega)
  have h₄ : d+m^2 ≤ S := Nat.le_add_right ..
  have h₅ : d+1 ≤ 2*S := by unfold S;omega
  have h₆ : S ≤ S*R := Nat.le_mul_of_pos_right _ hr
  have h₇ : w ≤ S := Nat.le_add_left ..
  have ht := Nat.mul_le_mul h₄ h₂
  have hu := Nat.mul_le_mul h₅ h₁
  rw [Nat.mul_assoc 2] at hu
  have hw := Nat.mul_le_mul_left (C*S) h₃
  have hy : total C r d m w =
      d+24+d*48+(8192*((d+m^2)*L^4)+(64*((d+1)*L)+C*S*L^r+w+64)+32)+48 := by
    unfold total Span.localCost Span.Pool.budget S L
    ring
  rw [hy,Nat.add_mul C 9000,Nat.add_mul (C*_)]
  change _ ≤ C*S*R + 9000*S*R
  rw [Nat.mul_assoc 9000]
  omega

theorem total_bound {A : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hA : 0 < A) (C r : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (full : Bool) (m w : ℕ),
      (w:ℝ) ≤ A*(width m:ℝ)^(exponent full δ) →
      (total C r (capacity c m) m w:ℝ) ≤ D*(width m:ℝ)^(exponent full (δ+δ)) := by
  obtain ⟨U,hU,hL⟩ := polylogBound (show (0:ℝ) < c by exact_mod_cast hc)
    (by norm_num : (0:ℝ)<2) hδ (r+4)
  refine ⟨(C+9000)*(c+1+A)*U,by positivity,fun full m w hw => ?_⟩
  have hd : 0 < capacity c m := by unfold capacity width;positivity
  have he : 2 ≤ exponent full δ := by unfold exponent;split<;>linarith
  have hu := hL m (capacity c m) hd (by unfold capacity;push_cast;norm_num)
  have hS : ((capacity c m + m^2 + w : ℕ) : ℝ) ≤
      (c+1+A)*(width m:ℝ)^(exponent full δ) := by
    have ht := mul_le_mul_of_nonneg_left (width_sq he m) (Nat.cast_nonneg (α:=ℝ) c)
    have hm : (m:ℝ)^2 ≤ (width m:ℝ)^2 := by gcongr;unfold width;omega
    unfold capacity
    push_cast
    linarith [width_sq he m]
  have h := Nat.cast_le (α:=ℝ) |>.mpr (total_le C r _ m w hd)
  push_cast at h hS
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hS
    (show (0:ℝ) ≤ C+9000 by positivity)) hu (by positivity) (by positivity)).trans_eq ?_)
  have hp : 0 < (width m:ℝ) := by linarith [width_one m]
  rw [show exponent full (δ+δ) = exponent full δ + δ by unfold exponent;ring,
    Real.rpow_add hp]
  ring

end Rank2.OnlineExtension
