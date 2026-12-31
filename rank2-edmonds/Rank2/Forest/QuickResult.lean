import Rank2.Forest.PrimalSpeed

/-! The subcubic result with an actual point and its nonzero
coordinates. This support may still contain dispensable variables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Pencil Polynomial

theorem point_and_support {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
      ∃ (k : ℕ) (_ : 0 < k) (q : Primal.Proc n p m k) (w : ℕ),
        (Primal.law false).Works q w P ∧
        (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(599/200+ε)) :=
  Primal.Quick.speed hε

theorem point_subcubic (C : ℝ) (hC : 0 < C) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧
      ∀ n p m : ℕ, (extent n p m : ℝ) ≤ C * width m →
      ∃ (k : ℕ) (_ : 0 < k) (q : Primal.Proc n p m k) (w : ℕ),
        (Primal.law false).Works q w P ∧
        (w : ℝ) ≤ D*(width m : ℝ)^((299999:ℝ)/100000) ∧ (299999:ℝ)/100000 < 3 := by
  let α : ℝ := 9/4+499/100000
  let β : ℝ := 299999/100000
  obtain ⟨A,P,hA,h⟩ := point_and_support (show (0:ℝ) < 499/100000 by norm_num)
  refine ⟨A*(C^α+1),P,by positivity,fun n p m hN => ?_⟩
  obtain ⟨k,hk,q,w,hq,hw⟩ := h n p m
  rw [show (599:ℝ)/200 + 499/100000 = β by unfold β; norm_num] at hw
  refine ⟨k,hk,q,w,hq,hw.trans ?_,by norm_num⟩
  have hn := Real.rpow_le_rpow (by positivity) hN (show 0 ≤ α by unfold α; norm_num)
  rw [Real.mul_rpow hC.le (by positivity)] at hn
  have hm := Real.rpow_le_rpow_of_exponent_le (Assembly.width_one m)
    (show α ≤ β by unfold α β; norm_num)
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hn.trans (mul_le_mul_of_nonneg_left hm (by positivity))) le_rfl) hA.le

end Rank2

