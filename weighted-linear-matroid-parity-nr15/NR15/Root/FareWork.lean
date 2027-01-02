import NR15.Root.FareLevel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

def allot (Q H : ℕ) (ε η : ℝ) := ⌈2 * (Q:ℝ) * rate Q H ε η⌉₊
include e
theorem allot_max :
    (allot Q H ε η:ℝ) ≤ 3 * Q * rate Q H ε η := by
  have b : 1 ≤ (Q:ℝ)*rate Q H ε η :=
    one_le_mul_of_one_le_of_one_le (Short.radix e.pos).le e.one
  have t := Nat.ceil_lt_add_one (show 0 ≤ 2 * (Q:ℝ) * rate Q H ε η by
    rw [mul_assoc];exact mul_nonneg (by norm_num) (zero_le_one.trans b))
  unfold allot
  linarith only [t,b]

theorem allot_min : (Q:ℝ) ≤ allot Q H ε η := by
  apply le_trans _ (Nat.le_ceil _)
  exact (show (Q:ℝ) ≤ 2 * Q by linarith [Short.radix e.pos]).trans
    (le_mul_of_one_le_right (by positivity) e.one)
theorem covers (q : R+1 ≤ Q) (f : Fits Q z D) (j : z ≤ 1/2+η) :
    Cargo.Work ε (allot Q H ε η) R (Port.width D) := by
  have h : Q ≤ allot Q H ε η := by exact_mod_cast allot_min e
  have m : Port.width D ≤ Q := by
    have a := f.trans (Real.rpow_le_rpow_of_exponent_le (Short.radix e.pos).le e.plot.unit)
    rw [Real.rpow_one] at a
    exact_mod_cast a
  refine ⟨q.trans h,m.trans h,?_⟩
  intro n t u
  have a : (n:ℝ) ≤ Q := by exact_mod_cast u.trans q
  have b : (Port.width D:ℝ) ≤ (Q:ℝ) ^ η * √(Q:ℝ) := by
    rw [sqrt_eq_rpow,← Real.rpow_add e.rpos,add_comm]
    exact f.trans (rpow_le_rpow_of_exponent_le (Short.radix e.pos).le j)
  have x : (n:ℝ) + Port.width D * √(n:ℝ) ≤ 2 * Q * (Q:ℝ)^η := by
    have g := mul_le_mul b (Real.sqrt_le_sqrt a) (by positivity) (by positivity)
    rw [mul_assoc,Real.mul_self_sqrt e.rpos.le] at g
    have r := le_mul_of_one_le_right (show 0 ≤ (Q:ℝ) by positivity)
      (one_le_rpow (Short.radix e.pos).le e.plot.pos)
    linarith only [a,g,r]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg t)
  apply le_trans (mul_le_mul x (rpow_le_rpow (by positivity) a e.slack.le)
    (by positivity) (by positivity))
  apply le_trans _ (Nat.le_ceil _)
  unfold Band.rate
  rw [mul_assoc (2*(Q:ℝ)),mul_assoc 4096]
  have := e.fx
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (Band.factor_pw e.pos e.slack H) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4096))) (by positivity)

end NR15.Root.Fare
