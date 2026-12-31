import Rank2.Meso.Restart
import Rank2.Meso.Bound

/-! Time for a fresh pivot and one phase, charged against the target gap. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

variable {d n p m i j k u v l w A B Q G t h b c : ℕ} {ε δ D e α β γ : ℝ}
  {P H : ℕ[X]} {q r : Stage d n p m} {t₁ t₂ : ℝ}

open PivotLocal

def fee (Q : ℕ) (D : ℝ) := 76*((Q+4:ℕ)^905:ℕ)+D

theorem fee_pos (Q : ℕ) (hD : 0 < D) : 0 < fee Q D := by
  unfold fee;positivity

theorem fee_bound (Q : ℕ) (hk : (k:ℝ) ≤ 2 * (width m:ℝ)^γ)
    (he : 905/400+γ ≤ e) (hw : (w:ℝ)*k ≤ D*(width m:ℝ)^e) :
    ((38*Scale.radius Q m^905+w:ℕ):ℝ) * k ≤ fee Q D * (width m:ℝ)^e := by
  have hu := Scale.power Q m 905
  have hp : 0 < (width m:ℝ) := by unfold width;positivity
  have hh := Real.rpow_le_rpow_of_exponent_le (Scale.pos m) he
  rw [Real.rpow_add hp] at hh
  rw [show (1/400:ℝ)*(↑(905:ℕ):ℝ) = 905/400 by norm_num] at hu
  have h₀ := mul_le_mul hu hk (Nat.cast_nonneg _) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hh
    (by positivity : (0:ℝ) ≤ (((Q+4:ℕ)^905:ℕ):ℝ))
  rw [fee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h₀,h₁,hw]

theorem small_fee (Q : ℕ) (hε : 0 < ε)
    (hw : (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)) :
    ((38*Scale.radius Q m^905+w:ℕ):ℝ) ≤ fee Q D * (width m:ℝ)^(5/2+ε) := by
  simpa using fee_bound (m := m) (k := 1) (γ := 0) (D := D) (w := w)
    (e := 5/2+ε) Q (by norm_num) (by linarith) (by simpa using hw)

theorem charged (hs : Supplies Q A G δ) {p₀ : Phase d n p m} (hq : PhaseOK p₀ k w P)
    (hH : ∀ b d m h, rebuild G (Scale.radius Q m) b h +
        P.eval (b+2+d+m+h) ≤ H.eval (b+d+m+h)) (hn : n ≤ 4*width m) (hp : p ≤ 4*width m)
    (hk : (k:ℝ) ≤ 2 * (width m:ℝ)^γ) (he : 905/400+γ ≤ e)
    (hw : (w:ℝ)*k ≤ D*(width m:ℝ)^e) (B : ℕ) :
    Bridge d n p m (B*k) k (B*k) (B*fee Q D * (width m:ℝ)^e) H := by
  have hb := repeat_calls (fixed hs hq hH hn hp) (B*k)
  have hl := mul_le_mul_of_nonneg_left (fee_bound Q hk he hw) (Nat.cast_nonneg (α := ℝ) B)
  exact hb.weaken le_rfl le_rfl le_rfl (by rw [Nat.cast_mul];linarith only [hl])

end Rank2.Meso
