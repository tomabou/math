import Rank2.Assembly.Rational

/-! The extension overhead has a factor logarithmic cubed in the
capacity. Here the loss is allocated explicitly within the slack. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Extension Code
variable {w' D c : ℕ} {full : Bool} {δ ε : ℝ}

theorem logarithmic (hδ : 0 < δ) : ∃ D : ℝ, 0 < D ∧
    ∀ d : ℕ, 0 < d → (logarithm d:ℝ) ≤ D*(d:ℝ)^δ := by
  have ha : 1 < (2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨D,hD,h⟩ := MM.absorb 1 (by norm_num : (0:ℝ) ≤ 1) ha
  refine ⟨D,hD,fun d hd => ?_⟩
  have he : (2:ℝ)^Nat.log 2 d ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hi := Real.rpow_le_rpow (by positivity) he hδ.le
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)] at hi
  exact le_trans (by simpa [logarithm] using h (Nat.log 2 d))
    (mul_le_mul_of_nonneg_left hi hD.le)

theorem polylog (hc : 0 < c) (hδ : 0 < δ) : ∃ D : ℝ, 0 < D ∧
    ∀ m : ℕ, (logarithm (capacity c m):ℝ)^3 ≤ D*(width m:ℝ)^δ := by
  obtain ⟨D,hD,h⟩ := logarithmic (by linarith : 0 < δ/6)
  refine ⟨(D*(c:ℝ)^(δ/6))^3,by positivity,fun m => ?_⟩
  have hw : 0 < width m := by unfold width; omega
  have hh := h (capacity c m) (by unfold capacity; positivity)
  simp only [capacity,Nat.cast_mul,Nat.cast_pow] at hh
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    ← mul_assoc] at hh
  refine (pow_le_pow_left₀ (by positivity) hh 3).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num
  ring_nf
  simp

theorem overhead_width (c m : ℕ) :
    Extension.overhead m (capacity c m) ≤
      (160+20*c)*width m^2*logarithm (capacity c m)^3 := by
  let d := capacity c m
  let h := logarithm d
  let M := width m
  have hM : 1 ≤ M := by unfold M width; omega
  have h₀ : 1 ≤ h := logarithm_pos _
  have h₁ : h ≤ h^3 := by
    simpa using Nat.pow_le_pow_right h₀ (by decide : 1 ≤ 3)
  have h₂ : h^2 ≤ h^3 := Nat.pow_le_pow_right h₀ (by decide)
  have h₃ : 1 ≤ h^3 := h₀.trans h₁
  have hw : M ≤ M^2 := by simpa using Nat.pow_le_pow_right hM (by decide : 1 ≤ 2)
  have hh : cellW h ≤ 8*h^3 := by unfold cellW matCost; nlinarith
  have hg : gridW m h ≤ 44*M^2*h^3 := by
    unfold gridW matCost
    have hu : m ≤ M := by unfold M width; omega
    calc
      _ ≤ M*2 * (M*2*(8*h^3+2*h^3) + 2*h^3) := by gcongr <;> omega
      _ ≤ 44*M^2*h^3 := by nlinarith [Nat.mul_le_mul_right (h^3) hw]
  have ha : alphaW d ≤ d*(6*h^3) := Nat.mul_le_mul_left _ (by change 1+3*h+2 ≤ _; omega)
  have ht : cellW h ≤ 8*M^2*h^3 := hh.trans (by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
  calc
    _ ≤ d*(6*h^3) + (4*d*h^3 + (8*M^2*h^3 +
        (d*(8*h^3+2*h^3)+3*(44*M^2*h^3)))) := by
      change alphaW d + (4*d + (cellW h + (d*(cellW h+2) + 3*gridW m h))) ≤ _
      exact Nat.add_le_add ha (Nat.add_le_add (Nat.le_mul_of_pos_right _ h₃)
        (Nat.add_le_add ht (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul_left 3 hg))))
    _ ≤ _ := by
      change c*M^2*(6*h^3) + (4*(c*M^2)*h^3 + (8*M^2*h^3 +
        (c*M^2*(8*h^3+2*h^3)+3*(44*M^2*h^3)))) ≤ (160+20*c)*M^2*h^3
      ring_nf
      omega

theorem factor_width (D d : ℕ) : Extension.factor D d ≤ (18*D+6)*logarithm d^3 := by
  have hh : 1 ≤ logarithm d ^ 3 := one_le_pow₀ (logarithm_pos _)
  unfold Extension.factor
  rw [add_mul,mul_assoc]
  omega

end Rank2.Assembly

