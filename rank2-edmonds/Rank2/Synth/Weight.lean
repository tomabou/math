import Rank2.Synth.Language

/-! Budget of an integral expression. Products add budgets and a
sum consumes one more unit than its larger summand. -/
set_option autoImplicit false
namespace Rank2.Synth

def Tm.light : Tm → Bool
  | .inv _ => false
  | .neg u => u.light
  | .add u v | .mul u v => u.light && v.light
  | _ => true

def Tm.weight : Tm → ℕ
  | .var _ => 1
  | .zero | .one => 0
  | .neg u | .inv u => u.weight
  | .add u v => max u.weight v.weight + 1
  | .mul u v => u.weight + v.weight

variable {K : Type} [Field K]

def Integral (x : ℕ → K) (b : ℕ) (y : K) : Prop :=
  ∃ t : Tm, t.light = true ∧ t.weight ≤ b ∧ t.eval x = y

def Fraction (x : ℕ → K) (b : ℕ) (y : K) : Prop :=
  ∃ d : K, d ≠ 0 ∧ Integral x b d ∧ Integral x b (y*d)

end Rank2.Synth
