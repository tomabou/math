import Rank2.OnlineExtension.Price

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- Uniform in every allocation up to a polynomial envelope. The
exponent may be any positive real, even when the envelope is not an
integer power. -/
theorem polylogBound {A s η : ℝ} (hA : 0 < A) (hs : 0 < s) (hη : 0 < η) (r : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ m n : ℕ, 0 < n → (n : ℝ) ≤ A*(width m:ℝ)^s →
      (limit n:ℝ)^r ≤ D*(width m:ℝ)^η := by
  let t := η/(s*(r+1:ℝ))
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨D,hD,h⟩ := Assembly.logarithmic ht
  refine ⟨(2*D*A^t)^(r+1),by positivity,fun m n hn hu => ?_⟩
  have hl : (1:ℝ) ≤ limit n := by exact_mod_cast (show 1 ≤ limit n by unfold limit;omega)
  have hp : 0 < (width m:ℝ) := lt_of_lt_of_le (by norm_num) (width_one m)
  have h₀ : (limit n:ℝ) ≤ (2*D*A^t)*(width m:ℝ)^(s*t) := by
    calc
      _ ≤ 2*(logarithm n:ℝ) := by
        exact_mod_cast (show limit n ≤ 2*logarithm n by unfold limit logarithm;omega)
      _ ≤ 2*(D*(n:ℝ)^t) := by gcongr;exact h n hn
      _ ≤ 2*(D*(A*(width m:ℝ)^s)^t) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow hA.le (by positivity),← Real.rpow_mul hp.le];ring
  refine (pow_le_pow_right₀ hl (Nat.le_succ r)).trans
    ((pow_le_pow_left₀ (by positivity) h₀ (r+1)).trans_eq ?_)
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  have he : s*t*((r+1:ℕ):ℝ) = η := by
    unfold t
    push_cast
    field_simp
  rw [he]

theorem room_budget {A : ℝ} (l : ℕ)
    (he : 2 ≤ ε) (hw : (w:ℝ) ≤ A*(width m:ℝ)^ε) :
    ((room l m+w:ℕ):ℝ) ≤ (3*l+300+A)*(width m:ℝ)^ε := by
  unfold room
  push_cast
  rw [add_mul (3*(l:ℝ)+300) A]
  exact add_le_add (mul_le_mul_of_nonneg_left (width_sq he m) (by positivity)) hw

theorem paid_bound {A : ℝ} (hδ : 0 < δ) (hA : 0 < A) (l c u a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (full : Bool) (m w : ℕ),
      (w:ℝ) ≤ A*(width m:ℝ)^(exponent full δ) →
      (fee l m c u a b w:ℝ) ≤ D*(width m:ℝ)^(exponent full (δ+δ)) := by
  let T := 3*(l:ℝ)+300+A
  have hT : 0 < T := by unfold T;positivity
  obtain ⟨D,hD,h⟩ := polylogBound hT (show 0 < 7/2+δ by linarith) hδ 2
  have hr : 0 < overhead c u a b := by unfold overhead;omega
  refine ⟨8192*overhead c u a b*T*D,by positivity,fun full m w hw => ?_⟩
  have he : 2 ≤ exponent full δ := by unfold exponent;split<;>linarith
  have hb : exponent full δ ≤ 7/2+δ := by unfold exponent;split<;>linarith
  have hi := room_budget l he hw
  have hp : 0 < (width m:ℝ) := by linarith [width_one m]
  have hn : 0 < room l m+w := by unfold room width;positivity
  have hL := h m (room l m+w) hn (hi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (width_one m) hb) hT.le))
  have hf := Nat.cast_le (α:=ℝ) |>.mpr (fee_le l m c u a b w)
  push_cast at hf hi
  refine hf.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hi (show 0 ≤ (8192:ℝ)*(overhead c u a b:ℝ) by positivity))
    hL (by positivity) (by positivity)).trans_eq ?_)
  rw [show exponent full (δ+δ) = exponent full δ + δ by unfold exponent;ring,
    Real.rpow_add hp]
  unfold T
  ring

end Rank2.OnlineExtension
