import Rank2.Precision.Length
import Rank2.Precision.Walk

/-! Polynomial length on the whole numerical execution, including reads,
the output, all integer and address literals and the numerator and
denominator of each field operation before reduction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Precision
open Polynomial Pencil

variable {n p m b : ℕ}

theorem stored_input (a : Data n p m ℚ) (h : inputLength a ≤ b) :
    Stored b (Data n p m) a := by
  obtain ⟨hA,hU,hV⟩ := input_small a
  exact ⟨fun i j => scalar ((hA i j).trans h),
    fun k i j => scalar ((hU i (k,j)).trans h),
    fun k i j => scalar ((hV (k,i) j).trans h)⟩

def Covers (q : Solver n p m) (a : Data n p m ℚ) (b : ℕ) : Prop :=
  Stored b (Data n p m) a ∧ (q.run bits a).peak ≤ b ∧ Walk b q a ∧
  Stored b (Both Index (Mask m)) (q.run bits a).val

theorem covers {P : ℕ[X]} {q : Solver n p m} (hq : Normal.Simple (2+n+p+m) q)
    (a : Data n p m ℚ) (hp : (q.run bits a).peak ≤ P.eval (inputLength a)) :
    Covers q a ((bound P).eval (binaryLength a)) := by
  rw [bound_eval]
  have hb := binary_le a
  have hl := hp.trans (eval_le P hb)
  have hs := dimensions a
  have hi := stored_input a (show inputLength a ≤ P.eval (binaryLength a) + binaryLength a + 3
    by omega)
  exact ⟨hi,by omega,walk hq (by omega) hi (by omega)⟩

end Rank2.Precision
