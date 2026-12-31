import Rank2.Internal.BankBudget

/-! A path-copying implementation of both solvers with the same
asymptotic exponents and rational-height polynomial. The programs
remain nonuniform in their static wiring. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank
open Rank2.Assembly Polynomial

def Persistent (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
    ∃ (q : Solver n p m) (w : ℕ),
      Solves full q w P ∧ (w:ℝ) ≤
        D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(exponent full ε))

theorem persistent {ε : ℝ} (h : 0 < ε) (ht : Target (ε/2)) : Persistent ε := by
  obtain ⟨D,P,hD,hq⟩ := ht
  obtain ⟨C,hC,hf⟩ := small_power (slack_pos h)
  refine ⟨C*(2*(D+50))^(slack ε+1),P,by positivity,fun n p m full => ?_⟩
  obtain ⟨q,w,hq',hw⟩ := hq n p m full
  refine ⟨q,_,solves hq',?_⟩
  have ht : 0 < total n p m w := by unfold total extent; positivity
  have hs := grow (n := n) (p := p) (m := m) (full := full) h hD hw
  calc
    _ = (fee (total n p m w):ℝ)*total n p m w := Nat.cast_mul ..
    _ ≤ C*((total n p m w:ℝ)^(slack ε+1)) := by
      rw [Real.rpow_add_one (by positivity),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hf _ ht) (by positivity)
    _ ≤ C*((2*(D+50))^(slack ε+1)*upper n p m full ε) :=
      mul_le_mul_of_nonneg_left hs hC.le
    _ = _ := (mul_assoc _ _ _).symm

end Rank2.Bank
