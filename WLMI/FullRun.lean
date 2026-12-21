import WLMI.PreparationBound
import WLMI.Transfer.FiniteScalars
import WLMI.ReportRun

/-!
# Compatibility of the generated solver with all scalar types

The reduction to a small subfield is a mathematical argument about the
same execution, including its random tape. It is never performed in code.
-/
noncomputable section
namespace WLMI
open LV Twin Setup

variable {r n t d : ℕ} {K : Type u} [Field K] [DecidableEq K]

theorem solution (p : Compiler) (x : Input K r n)
    (h : Uniform.Implements (p.run (r,n)).1 r n t d) :
    Solves (p.run (r,n)).1 x t d := by
  obtain ⟨F,hF,g,y,rfl⟩ := Scalar.restrict_input x
  classical
  apply Solves.change g
  obtain ⟨Ω,q,eq,ht,hm⟩ := h F
  rw [← eq]
  exact solves_of_typed q ht y (hm y)

end WLMI
