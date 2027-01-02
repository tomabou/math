import NR15.Flag.Tariff
import NR15.Flag.RailGrant
import NR15.Flag.StrokeRide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rail
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Held.Online.Flex.Mass
open NR15.Flag.Consent
variable {F : Type} [Field F] [DecidableEq F] {z : Branched.Job F}
  {b M h n : ℕ} {δ : ℝ}

structure Sized (z : Branched.Job F) (h n : ℕ) : Prop where
  span : Forest.spanTree z.1 ≤ 4*(h*h)
  pairs : z.1.1.2 ≤ n
  rows : Window.rows z.2 ≤ 2*(h*h)
  width : Window.axes z.2 ≤ 2*n
  active : z.1.1.1 ≤ h*h
  high : 0 < h*h
  room : h*h ≤ n

theorem Sized.work_le (a : Sized z h n) : work z ≤ (40*(h*h)*n:ℕ) := by
  have w := a.span
  have e := w.trans (Nat.mul_le_mul_left _ a.room)
  have hi := a.rows
  have wi := a.width
  have k := a.active
  have x := a.high
  have q := a.room
  have y : Window.rows z.2 + 1 ≤ 3*(h*h) := by omega
  have t : Window.axes z.2 + 1 ≤ 3*n := by omega
  have o : z.1.1.1+1 ≤ 2*(h*h) := by omega
  have j : z.1.1.2 ≤ (h*h)*n := a.pairs.trans (Nat.le_mul_of_pos_left _ x)
  change (Forest.spanTree z.1:ℝ)*Forest.spanTree z.1 +
    z.1.1.2 + (((Window.axes z.2:ℝ)+1)*(Window.rows z.2+1) +
    ((Window.axes z.2:ℝ)+1)*(z.1.1.1+1)) ≤ _
  have goal := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul w e) j)
    (Nat.add_le_add (Nat.mul_le_mul t y) (Nat.mul_le_mul t o))
  refine le_trans ?_ (Nat.cast_le.mpr (goal.trans (show _ ≤ 40*(h*h)*n from ?_)))
  · push_cast;exact le_rfl
  · nlinarith only [Nat.zero_le (h*h*n)]

theorem Sized.invoice (a : Sized z h n) (u₀ : 0 < b) (hb : b ≤ 2*h) (hw : M ≤ b*b) (d : 0 < δ) :
    Stroke.invoice δ z b M ≤ Consent.charge δ h n b := by
  let k := Window.height z b
  let l := Window.columns z b
  have u : b*b ≤ 4*(h*h) := (Nat.mul_le_mul hb hb).trans_eq (by ring)
  have g := a.rows
  have j := a.width
  have x := a.active
  have e := a.high
  have q := a.room
  have y : k ≤ 90*(h*h) := by
    change 20*(Window.rows z.2 + 1)+z.1.1.1+b*b ≤ _
    omega
  have l₀ : l ≤ 90*n := by
    change 20*(Window.axes z.2 + 1)+z.1.1.1+b*b ≤ _
    omega
  have o : logFactor l ≤ logFactor (90*n) := logFactor_mono l₀
  have a₁ := Nat.mul_le_mul (Nat.mul_le_mul (boards u₀ hw k)
    (Nat.mul_le_mul y l₀)) (Nat.pow_le_pow_left o 3)
  have a₂ : 40*(h*h)*n ≤ 40*(h*h)*n*b*(logFactor (90*n))^3 :=
    (Nat.le_mul_of_pos_right _ u₀).trans (Nat.le_mul_of_pos_right _
      (Nat.one_le_pow _ _ (logFactor_pos _)))
  have f : 1 ≤ ((4*(h*h):ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) d.le
  have m := (a.work_le).trans (Nat.cast_le.mpr a₂)
  have t₁ := m.trans (le_mul_of_one_le_left (by positivity) f)
  have t₂ : moveTime δ k l b (4*M+2) ≤ ((4*(h*h):ℕ):ℝ)^δ *
      ((7*b*(90*(h*h)*(90*n))*(logFactor (90*n))^3:ℕ):ℝ) := by
    unfold moveTime
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr u) d.le)
      (Nat.cast_le.mpr a₁) (by positivity) (by positivity)
  refine (add_le_add t₁ t₂).trans ?_
  unfold Consent.charge
  rw [← mul_add,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  linarith only [Nat.zero_le ((h*h)*n*b*(logFactor (90*n))^3)]
end NR15.Flag.Rail

