import WLMI.BodyHeight.Consequence
import WLMI.SetupHeight.Prepared
import WLMI.FullRun

/-! # Intermediate bounds on the actual dimension compiler and generated program -/
noncomputable section
namespace WLMI.BodyHeight
open Setup Twin History WeightBits

/-- The same witness works for both timing and size. No hypothesis about
products is needed for the first three conjuncts. -/
theorem prepared_body :
    ∃ (C d D k : ℕ) (p : Compiler),
      (∀ r n : ℕ, (p.run (r,n)).2 ≤ work k r n ∧
        Uniform.Implements (p.run (r,n)).1 r n
          (LV.budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3)) ∧
      (∃ M e : ℕ, ∀ r n, SetupPeak p r n (M*(1+r+n)^e)) ∧
      Certificate p ∧ (BoundedLevels p → FieldOperands p → PolynomialBits p) := by
  obtain ⟨C,d,D,k,p,h,s,gs⟩ := prepared_polynomial
  refine ⟨C,d,D,k,p,h,gs,certificate gs,criterion (D:=8*Setup.charge k*k^k+D+73) s gs ?_⟩
  intro r n A B w ξ
  obtain ⟨hb,hs⟩ := h r n
  obtain ⟨hw,_⟩ := report_run (solution p (input A B w) hs)
  have hg := (hb.trans (setup_bound k r n)).trans (LV.budget_worst (by omega) _ _ _)
  have hu := (ioTime_le r n).trans
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) (max 1 r)))
  exact (hw ξ).2.trans ((Nat.add_le_add (Nat.add_le_add_right hg _) hu).trans_eq (by ring))

end WLMI.BodyHeight
