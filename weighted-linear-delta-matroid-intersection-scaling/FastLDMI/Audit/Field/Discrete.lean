import FastLDMI.Audit.Field.Plain

/-! Arithmetic and comparison on an integral weight slot can be done
on the stored signed integer. The permitted opcodes in these four
programs require no other operations on weights. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical

set_option synthInstance.maxSize 1800

variable {K A B : Type} [Field K] [DecidableEq K]
  {z : K → Bool} {f : A → B}

def discrete (p : Code (arithmetic K ℚ) f) : Prop :=
  ∀ x r, p.Exec x r → plain r

theorem of_simple {p : Code (arithmetic K ℚ) f} (h : ZeroOracle z)
    (v : simple (fromTest h p).control = true) : discrete p :=
  fun x r e => trace v ((fromTest_exec h p x r).mpr e)

theorem stages (h : ZeroOracle z) (n x y : ℕ) :
    let w := shape K n x y
    discrete (front K n x y) ∧ discrete w.prepare.code ∧
      discrete w.finish.code ∧ discrete (back K n x y) := by
  obtain ⟨a,b,c,d⟩ := integral h n x y
  exact ⟨of_simple h a,of_simple h b,of_simple h c,of_simple h d⟩

omit [DecidableEq K] in
theorem signed (z : K → Bool) (a b : ℤ) :
    let o := primitives ℚ z
    o.nil = ((0 : ℤ) : ℚ) ∧
    o.plus (a : ℚ) (b : ℚ) = ((a+b : ℤ) : ℚ) ∧
    o.minus (a : ℚ) (b : ℚ) = ((a-b : ℤ) : ℚ) ∧
    o.le (a : ℚ) (b : ℚ) = decide (a ≤ b) := by
  simp [primitives]

end FastLDMI.Audit.FieldCheck
