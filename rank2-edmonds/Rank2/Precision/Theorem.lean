import Rank2.Precision.Execution
import Rank2.Uniform.Cost

/-! A joint theorem allowing the same execution to be inspected down
to all temporary values. Exponents concern the numerical execution. -/
set_option autoImplicit false
namespace Rank2.Synth
open Pencil Polynomial

theorem Contract.execution {ε : ℝ} {f : Family} (h : Contract ε f) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
      let q := f n p m full
      Normal.Simple (2+n+p+m) q ∧
      (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : K → ℕ),
        let R := q.run g a
        R.val.1 = rank a (Support.all m) ∧
        R.work ≤ q.longest ∧ (q.longest:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) +
          (width m:ℝ)^((if full then 7/2 else 599/200)+ε)) ∧
        (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)) ∧
      (∀ a : Data n p m ℚ, Precision.Covers q a (P.eval (Precision.binaryLength a))) := by
  obtain ⟨D,P,hD,hs⟩ := h
  refine ⟨D,Precision.bound P,hD,fun n p m full => ?_⟩
  obtain ⟨hu,hv,hw⟩ := hs n p m full
  exact ⟨hu,hv,fun a => Precision.covers hu a (hw a)⟩

end Rank2.Synth
