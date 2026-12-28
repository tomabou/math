import GMP.Greedy
import GMP.PolicyProof
import GMP.Time.Scalar

/-!
# Fixed rational thresholds as checked index expressions

Only fixed exponents are used. Each exponent specializes to a finite
straight-line expression of individual multiplications, by squaring and
possibly multiplying by the base. No real-valued test or exponentiation
instruction is available in the scalar language.
-/

namespace GMP.Outer

open GMP.Cost GMP.Reduction.ArrayCode

/-- The exponent is a parameter of the expression, never an array of
bits or an arbitrary input-size exponent. -/
def power (u : ℕ) (x : ℕ) : Run ℕ :=
  if u = 0 then ret 1 else
  Cost.bind (power (u / 2) x) fun y =>
  if u % 2 = 0 then Cost.mul y y else
    Cost.bind (Cost.mul y y) fun z => Cost.mul z x
termination_by u
decreasing_by omega

def ticks (u : ℕ) : ℕ :=
  if u = 0 then 0 else ticks (u / 2) + if u % 2 = 0 then 2 else 4
termination_by u
decreasing_by omega

theorem power_eq (u x : ℕ) : power u x = (x^u,ticks u) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rw [power,ticks]
    by_cases hz : u = 0
    · subst u
      simp [ret]
    rw [ite_eq_right hz,ite_eq_right hz,ih _ (show u/2 < u by omega)]
    by_cases even : u % 2 = 0
    · simp only [ite_eq_left even]
      change (x^(u/2) * x^(u/2), ticks (u/2)+2) = _
      rw [← pow_add,show u/2 + u/2 = u by omega]
    simp only [ite_eq_right even]
    change (x^(u/2) * x^(u/2) * x, ticks (u/2)+4) = _
    rw [← pow_add,← pow_succ,show u/2 + u/2 + 1 = u by omega]

theorem ticks_bound (u : ℕ) : ticks u ≤ 4*u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rw [ticks]
    split
    · omega
    · have := ih (u/2) (by omega)
      split <;> omega

theorem exprPower {F : Type} [Field F] [DecidableEq F] (u : ℕ) :
    Expr F (power u) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    have split : power u = fun x => if u = 0 then ret 1 else
        Cost.bind (power (u / 2) x) fun y =>
        if u % 2 = 0 then Cost.mul y y else
        Cost.bind (Cost.mul y y) fun z => Cost.mul z x := by
      funext x
      rw [power]
    rw [split]
    by_cases hz : u = 0
    · simp only [hz,ite_true]
      exact .value .index (.lit .index 1)
    simp only [ite_eq_right hz]
    apply letExpr (ih _ (by omega))
    by_cases even : u % 2 = 0
    · simp only [ite_eq_left even]
      exact .idx .mul (.snd .arg) (.snd .arg)
    simp only [ite_eq_right even]
    apply letExpr
    · exact .idx .mul (.snd .arg) (.snd .arg)
    exact .idx .mul (.snd .arg) (.fst (.fst .arg))

def within (a b : ℕ) (n ℓ : ℕ) : Run Bool :=
  Cost.bind (power b ℓ) fun left =>
  Cost.bind (power a n) fun right =>
  Cost.le left right

theorem within_eq (a b n ℓ : ℕ) :
    within a b n ℓ = (decide (ℓ^b ≤ n^a),ticks b+(ticks a+1+1)+1) := by
  simp only [within,power_eq,Cost.bind,Cost.le]

theorem exprWithin {F : Type} [Field F] [DecidableEq F] (a b : ℕ) :
    Expr F (fun z : ℕ × ℕ => within a b z.1 z.2) := by
  unfold within
  apply letExpr
  · exact .input (.snd .arg) (exprPower b)
  apply letExpr
  · exact .input (.fst (.fst .arg)) (exprPower a)
  exact .idx .le (.snd (.fst .arg)) (.snd .arg)

def quotaTest (u : ℕ) (n ℓ x : ℕ) : Run Bool :=
  Cost.bind (power u x) fun a =>
  Cost.bind (power 64 ℓ) fun b =>
  Cost.bind (Cost.mul a b) fun y =>
  Cost.bind (power 63 n) fun z =>
  Cost.le y z

theorem quotaTest_eq (u n ℓ x : ℕ) :
    quotaTest u n ℓ x = (decide (x^u * ℓ^64 ≤ n^63),
      ticks u + (ticks 64 + (1 + (ticks 63 + 1 + 1) + 1) + 1) + 1) := by
  simp only [quotaTest,Cost.bind,power_eq,Cost.mul,Cost.le]

theorem exprQuota {F : Type} [Field F] [DecidableEq F] (u : ℕ) :
    Expr F (fun z : (ℕ × ℕ) × ℕ => quotaTest u z.1.1 z.1.2 z.2) := by
  unfold quotaTest
  apply letExpr
  · exact .input (.snd .arg) (exprPower u)
  apply letExpr
  · exact .input (.snd (.fst (.fst .arg))) (exprPower 64)
  apply letExpr
  · exact .idx .mul (.snd (.fst .arg)) (.snd .arg)
  apply letExpr
  · exact .input (.fst (.fst (.fst (.fst (.fst .arg))))) (exprPower 63)
  exact .idx .le (.snd (.fst .arg)) (.snd .arg)

end GMP.Outer
