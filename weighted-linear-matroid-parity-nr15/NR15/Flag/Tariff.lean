import NR15.Flag.Pass

/-! A common trial costs the table area times one side of the time
window. This bound is valid also for the last band with one or two
remaining live rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consent
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Held.Online.Flex.Mass
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {t : Digit.Stage F}
  {s : Digit.Frame F} {v : RankedGrid F} {b M h n : ℕ} {δ : ℝ}

def charge (δ : ℝ) (h n b : ℕ) : ℝ :=
  ((4*(h*h):ℕ):ℝ)^δ * ((60000 * (h*h) * n * b * (logFactor (90*n))^3 : ℕ):ℝ)

theorem Active.work (a : Active t s) (r : t.rows ≤ h*h) (p : t.pairs + h*h ≤ n) :
    cost t s ≤ (40*(h*h)*n:ℕ) := by
  have w : Forest.spanTree (job t s).1 ≤ 4*(h*h) := by
    have g := t.bounds
    change t.rows+t.a.2.2.2.1+2 ≤ _
    omega
  have e : Forest.spanTree (job t s).1 ≤ 4*n := w.trans (by omega)
  have hi : Digit.height s ≤ 2*t.rows := a.stored.rows
  have wi : Digit.width s ≤ 2*(t.pairs+t.rows) := a.stored.span
  have k := t.bounds
  have y : Digit.height s + 1 ≤ 3*(h*h) := by omega
  have z : Digit.width s + 1 ≤ 3*n := by omega
  have o : t.rows+1 ≤ 2*(h*h) := by omega
  have j : t.pairs ≤ (h*h)*n :=
    (show t.pairs ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  change (Forest.spanTree (job t s).1:ℝ)*Forest.spanTree (job t s).1 +
    t.pairs + (((Digit.width s:ℝ)+1)*(Digit.height s+1) +
    ((Digit.width s:ℝ)+1)*(t.rows+1)) ≤ _
  have goal := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul w e) j)
    (Nat.add_le_add (Nat.mul_le_mul z y) (Nat.mul_le_mul z o))
  refine le_trans ?_ (Nat.cast_le.mpr (goal.trans (show _ ≤ 40*(h*h)*n from ?_)))
  · push_cast;exact le_rfl
  · nlinarith only [Nat.zero_le (h*h*n)]

theorem boards (hb : 0 < b) (hw : M ≤ b*b) (m : ℕ) :
    portions m b (4*M+2) ≤ 7*b := by
  have a : (4*M+2)/b ≤ 6*b := by
    apply Nat.le_of_mul_le_mul_right _ hb
    have c : 1 ≤ b*b := Nat.mul_pos hb hb
    refine (Nat.div_mul_le_self _ _).trans ?_
    rw [mul_assoc]
    omega
  exact (min_le_left ..).trans (by omega)


theorem Board.cost_bound (a : Board t s b M v) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n)
    (hb : b ≤ 2*h) (hw : M ≤ b*b) (d : 0 < δ) :
    invoice δ t s b M ≤ charge δ h n b := by
  let k := Window.height (job t s) b
  let l := Window.columns (job t s) b
  have g : Digit.height s ≤ 2*t.rows := a.stored.rows
  have j : Digit.width s ≤ 2*(t.pairs+t.rows) := a.stored.span
  have x := t.bounds
  have u : b*b ≤ 4*(h*h) :=
    (Nat.mul_le_mul hb hb).trans_eq (by ring)
  have y : k ≤ 90*(h*h) := by
    change 20*(Digit.height s + 1)+t.rows+b*b ≤ _
    omega
  have z : l ≤ 90*n := by
    change 20*(Digit.width s + 1)+t.rows+b*b ≤ _
    omega
  have o : logFactor l ≤ logFactor (90*n) := logFactor_mono z
  have a₁ := Nat.mul_le_mul (Nat.mul_le_mul (boards a.slot hw k)
    (Nat.mul_le_mul y z)) (Nat.pow_le_pow_left o 3)
  have a₂ : 40*(h*h)*n ≤ 40*(h*h)*n*b*(logFactor (90*n))^3 :=
    (Nat.le_mul_of_pos_right _ a.slot).trans (Nat.le_mul_of_pos_right _
      (Nat.one_le_pow _ _ (logFactor_pos _)))
  have e := t.bounds.2.1
  have f : 1 ≤ ((4*(h*h):ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) d.le
  have m := (a.toActive.work r p).trans (Nat.cast_le.mpr a₂)
  have t₁ := m.trans (le_mul_of_one_le_left (by positivity) f)
  have t₂ : moveTime δ k l b (4*M+2) ≤ ((4*(h*h):ℕ):ℝ)^δ *
      ((7*b*(90*(h*h)*(90*n))*(logFactor (90*n))^3:ℕ):ℝ) := by
    unfold moveTime
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr u) d.le)
      (Nat.cast_le.mpr a₁) (by positivity) (by positivity)
  refine (add_le_add t₁ t₂).trans ?_
  unfold charge
  rw [← mul_add,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  linarith only [Nat.zero_le ((h*h)*n*b*(logFactor (90*n))^3)]
end NR15.Flag.Consent
