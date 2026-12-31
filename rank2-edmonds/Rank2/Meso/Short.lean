import Rank2.Meso.Fee

/-! A bounded gap costs at most that many exact phases. These phases serve warm restarts and the final M^(49/100) gap alike. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

variable {d n p m i j k u v l w A B Q G t h b c : ℕ} {ε δ D e α β γ : ℝ}
  {P H : ℕ[X]} {q r : Stage d n p m} {t₁ t₂ : ℝ}

open PivotLocal Forest.Stripe

theorem clear (hε : 0 < ε) (hs : SmallPhase ε)
    (j : ℕ → ℕ) (hj : ∀ m, j m ≤ 2 * width m)
    (hg : ∀ m, (j m:ℝ) ≤ 2*(width m:ℝ)^γ) (he : 5/2+ε+γ ≤ e) :
    Stage.Speed j (fun _ => 0) e := by
  obtain ⟨c,D,P,hD,hq⟩ := hs
  obtain ⟨Q,A,G,hsup⟩ := supplies (by norm_num : (0:ℝ) < 1)
  obtain ⟨H,hH⟩ := reset_polynomial G Q P
  have hF := fee_pos Q hD
  refine ⟨c,2*fee Q D,peak 2 H,by positivity,?_⟩
  intro d n p m hu
  obtain ⟨q,w,hq,hw⟩ := hq d n p m hu
  obtain ⟨r,t,hr,ht⟩ := repeat_calls (fixed hsup hq hH hu.1 hu.2.1) (j m)
  have hi := (hj m).trans (Nat.mul_le_mul_left 2
    (show width m ≤ (width m)^2 by rw [sq];exact Nat.le_mul_of_pos_right _ (by unfold width;omega)))
  refine ⟨r,t,hr.done hi,ht.trans ?_⟩
  have hh := mul_le_mul (hg m) (small_fee Q hε hw)
    (Nat.cast_nonneg _) (by positivity)
  have hl := Real.rpow_le_rpow_of_exponent_le (Scale.pos m) he
  rw [Real.rpow_add (show 0 < (width m:ℝ) by unfold width;positivity)] at hl
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hl hF.le])

theorem warm (hε : 0 < ε) (hs : SmallPhase ε) : Stage.Warm ε := by
  refine clear (γ := 0) hε hs (fun _ => 2)
    (by intro m; unfold width;omega) (by intro m;norm_num) ?_
  linarith

theorem last (hε : 0 < ε) (hs : SmallPhase ε) :
    Stage.Speed (Stage.slack (49/100) 1) (fun _ => 0) (599/200+ε) := by
  refine clear (γ := 49/100) hε hs _ ?_ ?_ (by linarith)
  · intro m
    have hi := side_mono (n := width m) (by unfold width;omega)
      (by norm_num : (49:ℝ)/100 ≤ 1)
    rw [side_one] at hi
    change 1 * MM.side (width m) (49/100) ≤ 2 * width m
    omega
  · intro m
    rw [Stage.slack,one_mul]
    exact side_hi (show 0 < width m by unfold width;omega) (by norm_num)

end Rank2.Meso
