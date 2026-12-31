import Rank2.Forest.FromPrime
import Rank2.Prime.Speed
import Rank2.Internal.AuditTheorem

/-!
# Deterministic rank-two Edmonds algorithms

All stage, search, and algebraic primitives are supplied here.
The same work and peak guarantees also hold after eliminating all
auxiliary addressing and control data into a field decision tree.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Pencil Polynomial

theorem edmonds {ε : ℝ} (hε : 0 < ε) : Target ε :=
  from_prime hε (fun _ h => Prime.speed_all h)

theorem algebraic_tree {ε : ℝ} (hε : 0 < ε) : Audit.Standard ε :=
  Audit.standard (edmonds hε)

theorem rank_only {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ n p m : ℕ, ∃ (q : Solver n p m) (w : ℕ),
      Assembly.Works false q w P ∧
      (w : ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(599/200+ε)) := by
  obtain ⟨D,P,hD,h⟩ := edmonds hε
  exact ⟨D,P,hD,fun n p m => h n p m false⟩

theorem recover {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ n p m : ℕ, ∃ (q : Solver n p m) (w : ℕ),
      Assembly.Works true q w P ∧
      (w : ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(7/2+ε)) := by
  obtain ⟨D,P,hD,h⟩ := edmonds hε
  exact ⟨D,P,hD,fun n p m => h n p m true⟩

/-- At any fixed aspect bound N ≤ C (1+m), one concrete exponent
is 2.99999 < 3. The code is chosen before the field and input. -/
theorem subcubic (C : ℝ) (hC : 0 < C) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧
      ∀ n p m : ℕ, (extent n p m : ℝ) ≤ C * width m →
      ∃ (q : Solver n p m) (w : ℕ), Assembly.Works false q w P ∧
        (w : ℝ) ≤ D*(width m : ℝ)^((299999:ℝ)/100000) ∧ (299999:ℝ)/100000 < 3 := by
  let α : ℝ := 9/4+499/100000
  let β : ℝ := 299999/100000
  obtain ⟨A,P,hA,h⟩ := rank_only (show (0:ℝ) < 499/100000 by norm_num)
  refine ⟨A*(C^α+1),P,by positivity,fun n p m hN => ?_⟩
  obtain ⟨q,w,hq,hw⟩ := h n p m
  rw [show (599:ℝ)/200 + 499/100000 = β by unfold β; norm_num] at hw
  refine ⟨q,w,hq,hw.trans ?_,by norm_num⟩
  have hn := Real.rpow_le_rpow (by positivity) hN (show 0 ≤ α by unfold α; norm_num)
  rw [Real.mul_rpow hC.le (by positivity)] at hn
  have hm := Real.rpow_le_rpow_of_exponent_le (Assembly.width_one m)
    (show α ≤ β by unfold α β; norm_num)
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hn.trans (mul_le_mul_of_nonneg_left hm (by positivity))) le_rfl) hA.le

end Rank2

