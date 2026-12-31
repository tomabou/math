import Rank2.HeightLang.Fraction

/-! Test a proposed symbolic numerator and denominator. -/
set_option autoImplicit false
namespace Rank2.Synth

def fractionTest (t : Tm) (b : ℕ) (u d : Tm) : Fml :=
  if u.light ∧ d.light ∧ u.weight ≤ b ∧ d.weight ≤ b then
    .and (.not (.eq d .zero)) (.eq (.mul t d) u)
  else .no

variable {K : Type} [Field K] [DecidableEq K]
    {x : ℕ → K} {t u d : Tm} {b : ℕ}

theorem fractionTest_iff :
    (fractionTest t b u d).holds x ↔
      (u.light = true ∧ d.light = true ∧ u.weight ≤ b ∧ d.weight ≤ b) ∧
        d.eval x ≠ 0 ∧ t.eval x * d.eval x = u.eval x := by
  unfold fractionTest
  split <;> simp_all [Tm.eval]

end Rank2.Synth
