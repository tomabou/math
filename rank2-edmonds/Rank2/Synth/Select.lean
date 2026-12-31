import Rank2.SymbolRun.Inspect

/-! Feasibility of budgets for a fixed input shape. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {n p m b w : ℕ} {full : Bool}

def Succeeds (n p m : ℕ) (full : Bool) (w b : ℕ) : Prop :=
  ∃ t : Candidate n p m, t.depth ≤ w ∧ Approved full t b

theorem succeeds {t : Candidate n p m} (hw : t.depth ≤ w)
    (h : Approved full t b) : Succeeds n p m full w b :=
  ⟨t,hw,h⟩

end Rank2.Synth
