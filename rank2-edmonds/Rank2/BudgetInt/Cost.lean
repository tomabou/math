import Rank2.BudgetInt.Work

/-! A common integer program for the depth and the symbolic size bound.
The constants are independent of the dimensions and of the field. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {n p m r s : ℕ}


open Polynomial Assembly

theorem budgets {ε : ℝ} (hε : 0 < ε) (D : ℝ) (hD : 0 < D) (R : ℕ[X]) :
    ∃ (A : Config) (D' : ℝ) (P : ℕ[X]), 0 < D' ∧ ∀ (n p m : ℕ) (full : Bool),
    (D*((extent n p m:ℝ)^(9/4+ε/2)+(width m:ℝ)^(exponent full (ε/2))) ≤
      (A.work n p m full:ℝ)) ∧
    ((A.work n p m full:ℝ) ≤ D'*((extent n p m:ℝ)^(9/4+ε)+
      (width m:ℝ)^(exponent full ε))) ∧
    R.eval (extent n p m) ≤ A.limit n p m ∧
    (0 < n → 0 < p → ∀ a : Data n p m ℚ,
      (inputLength a + 1) * A.limit n p m + 2 ≤ P.eval (inputLength a)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt D
  obtain ⟨r,s,hs,hl,hu⟩ := BudgetInt.denominator hε
  obtain ⟨c,d,hg⟩ := BudgetInt.polynomial R
  let A : Config := ⟨k,r,s,c,d⟩
  have hh : BudgetInt.Window A ε := ⟨hs,hl,hu⟩
  obtain ⟨P,hP⟩ := BudgetInt.height A
  have hc : 0 < (A.scale:ℝ) := hD.trans hk
  refine ⟨A,(A.scale:ℝ)*(2:ℝ)^(ε+5),P,by positivity,fun n p m full => ?_⟩
  obtain ⟨h₁,h₂⟩ := hh.work hD hk.le n p m full
  exact ⟨h₁,h₂,hg (extent n p m) (by unfold extent;omega), hP n p m⟩

end Rank2.Synth
