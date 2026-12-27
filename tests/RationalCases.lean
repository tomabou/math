import WLMI

/-! # Regression checks for sampling, interrupted instructions and arithmetic growth -/
noncomputable section
namespace WLMI.RationalCases
open History Twin Model

example (a : ℚ) : Uniform.adjust a = 4*a + 2 := by
  simp [Uniform.adjust]

example (a : ZMod 2) : Uniform.adjust a = a := by
  simp [Uniform.adjust, show (2 : ZMod 2) = 0 by decide]

example : Uniform.adjust (0 : ℚ) = 2 := by simp [Uniform.adjust]

example (x : ℚ) : Uniform.nudge x ≠ 0 ∧ Uniform.nudge x ≠ 1 ∧ Uniform.nudge x ≠ -1 :=
  Uniform.rational_nudge x

example : Uniform.nudge (-1 : ℚ) = 2 ∧ Uniform.nudge (0 : ℚ) = 2 ∧
    Uniform.nudge (1 : ℚ) = 2 ∧ Uniform.nudge (-1/2 : ℚ) = -1/2 := by
  norm_num [Uniform.nudge]

example (l : ℕ) : Flag.Distinct (Scalar.basis (Uniform.nudge (-1/2 : ℚ)) l) :=
  Uniform.BinaryWords.adjusted _ _

example : History.inputBits (r:=0) (n:=0) Fin.elim0 Fin.elim0 Fin.elim0 = 1 := by
  simp [History.inputBits,History.matrixBits,History.enumerate,WeightBits.weightBits]

/- An inverse is charged two ticks. At one tick its value is not used.
The instruction remains observable once it completes, even though a
following instruction cannot finish within the same budget. -/
example (x : V) :
    (observe (.alarm 1 (.atom .kinv)) x).events = [] := by rfl

example (x : V) :
    (observe (.alarm 2 (.seq (.atom .kinv) (.atom .copy))) x).events =
      [(.kinv,x)] := by rfl

example (x : V) :
    (observe (.alarm 7 (.alarm 2 (.atom .kinv))) x).events = [] := by rfl

example (x : V) :
    (observe (.alarm 8 (.alarm 2 (.atom .kinv))) x).events =
      [(.kinv,x)] := by rfl

/- Why the local hypothesis in the general trace lemma matters. -/
def sq : Twin.Tree := .seq (.pair (.atom .copy) (.atom .copy)) (.atom .kmul)

def squares : ℕ → Twin.Tree
  | 0 => .atom .copy
  | n+1 => .seq (squares n) sq

theorem squares_run (n : ℕ) (a : ℚ) :
    ((squares n).schedule (.field a)).eval =
      (Value.field (a^(2^n)),1+4*n) := by
  induction n with
  | zero => simp [squares,Twin.Tree.schedule,Log.eval_pay,Log.eval,Instruction.apply,
      Instruction.ticks,addCost]
  | succ n ih =>
    rw [squares,Twin.Tree.schedule,Log.eval_bind,ih]
    change (Value.field ((a^(2^n))*(a^(2^n))),1+4*n+4) = _
    rw [pow_succ 2 n,pow_mul,pow_two,Nat.mul_succ,← Nat.add_assoc]

example (n : ℕ) :
    (((squares n).schedule (.field (2:ℚ))).eval.1.scalar).num.natAbs = 2^(2^n) := by
  rw [squares_run]
  change ((2:ℚ)^(2^n)).num.natAbs = _
  rw [← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_pow]
  simp
  rfl

end WLMI.RationalCases
