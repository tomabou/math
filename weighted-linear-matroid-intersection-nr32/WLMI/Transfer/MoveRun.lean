import WLMI.Transfer.MoveTree
import WLMI.Language.Direct
import WLMI.Transfer.ScalarChange

/-!
# The same erased program runs over arbitrary field embeddings
Restriction and transport are proofs about runs. The program itself
needs no field description and performs no conversion of the input.
-/
noncomputable section
namespace WLMI
open Twin
variable {F : Type u} {K : Type v} {r n : ℕ}

namespace Twin

theorem Draw.change_load (f : F → K) (d : Draw) (w : d.Space) :
    Value.change f (d.load w) = d.load w := by
  induction d with
  | empty | fair => rfl
  | pair p q ip iq => simp only [load,Value.change,ip,iq]
  | array k p ip => simp only [load,Value.change,ip]

theorem change_label (f : F → K) (a : Lab r n) :
    Value.change f (labelValue a) = labelValue a := by
  simp only [labelValue,Value.change]
  refine congrArg Value.array (funext fun i => ?_)
  cases a i <;> rfl

theorem change_output (f : F → K) (y : Output r n) :
    Value.change f (outputValue y) = outputValue y := by
  rcases y with ⟨_|a,b,c⟩ <;> simp only [outputValue,Value.change,change_label]

variable [Field F] [Field K] [DecidableEq F] [DecidableEq K] (g : F →+* K)

omit [DecidableEq F] [DecidableEq K] in
theorem change_input (x : Input F r n) :
    Value.change g (inputValue x) = inputValue (Scalar.convertInput g x) := rfl

theorem change_steps (p : RawCode) (x : Input F r n) (w : p.1.Space) :
    (steps p (Scalar.convertInput g x) w).eval =
      paint (Value.change g) (steps p x w).eval := by
  rw [steps_eval,steps_eval,← paint_add,← Tree.change_eval]
  simp only [Value.change,change_input,Draw.change_load]

end Twin

variable [Field F] [Field K] [DecidableEq F] [DecidableEq K]

def Solves (p : RawCode) (x : Input K r n) (t d : ℕ) :=
  (∀ w : p.1.Space, ∃ (y : Output r n) (u : ℕ),
    (steps p x w).eval = (outputValue y,u) ∧ Correct x y ∧ u ≤ d) ∧
  average p x ≤ (t:ℝ)

theorem Solves.change (g : F →+* K) {p : RawCode} {x : Input F r n} {t d : ℕ}
    (h : Solves p x t d) : Solves p (Scalar.convertInput g x) t d := by
  constructor
  · intro w
    obtain ⟨y,u,hv,hc,hu⟩ := h.1 w
    refine ⟨y,u,?_,(Scalar.correct g x y).mpr hc,hu⟩
    rw [change_steps,hv]
    simp only [paint,change_output]
  · simpa only [average,change_steps,paint] using h.2

end WLMI
