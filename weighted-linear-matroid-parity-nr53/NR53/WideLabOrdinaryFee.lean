import NR53.WideLabShortPresent
import NR53.WideLabSurveyAllowed

/-! Uniform budget for a bounded middle exchange. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Rounds Phys Phys.Bands Contacts.Remap Postorder.Split Pages.Compressed
variable {δ : ℝ} {u U a n m l h d D K : ℕ} {M : Mem (Pile F)}

section

def ordinaryFee (δ : ℝ) (u U : ℕ) : ℝ :=
  (U:ℝ) * ((u^12:ℕ):ℝ)^δ * (u:ℝ)^14 * logFactor (200*U)

def chartFee (u U : ℕ) : ℝ := (U:ℝ)*(u:ℝ)^12*logFactor (200*U)

structure Scale (δ : ℝ) (u U : ℕ) : Prop where
  more : 0 < δ
  less : δ ≤ 1/2
  pos : 0 < u
  wide : u^12 ≤ U

namespace Scale
variable (budgetScale : Scale δ u U)
include budgetScale

theorem big : 1 ≤ (U:ℝ) := Nat.one_le_cast.mpr ((pow_pos budgetScale.pos _).trans_le budgetScale.wide)
theorem unit : 1 ≤ (u:ℝ) := Nat.one_le_cast.mpr budgetScale.pos
theorem length : 1 ≤ (logFactor (200*U):ℝ) := Nat.one_le_cast.mpr (logFactor_pos _)
theorem room : (u:ℝ)^12 ≤ (U:ℝ) := by exact_mod_cast budgetScale.wide
theorem grow (i j : ℕ) (h : i ≤ j) : (u:ℝ)^i ≤ (u:ℝ)^j := pow_le_pow_right₀ budgetScale.unit h
theorem tall : 1 ≤ (u:ℝ)^12 := one_le_pow₀ budgetScale.unit
theorem extra : 1 ≤ ((u^12:ℕ):ℝ)^δ :=
  Real.one_le_rpow (Nat.one_le_cast.mpr (pow_pos budgetScale.pos _)) budgetScale.more.le

theorem chart : (U:ℝ)*(u:ℝ)^12 ≤ chartFee u U :=
  le_mul_of_one_le_right (by positivity) budgetScale.length

theorem small : (U:ℝ) ≤ chartFee u U :=
  (le_mul_of_one_le_right (by positivity) budgetScale.tall).trans budgetScale.chart

theorem cover : chartFee u U ≤ ordinaryFee δ u U := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (le_mul_of_one_le_right (Nat.cast_nonneg _) budgetScale.extra)
    (budgetScale.grow 12 14 (by decide)) (by positivity) (by positivity)) (by positivity)

theorem budget : 1 ≤ ordinaryFee δ u U := budgetScale.big.trans (budgetScale.small.trans budgetScale.cover)

theorem per_log (p : n ≤ 200*U) :
    (logFactor n:ℝ)+1 ≤ 2*(logFactor (200*U):ℝ) := by
  rw [two_mul]
  exact add_le_add (Nat.cast_le.mpr (logFactor_mono p)) budgetScale.length

end Scale

end

/-! Translation uses a constant number of visits per compressed slot and old frame. -/
namespace Scale
variable (rate : Scale δ u U)

include rate

end Scale

end Wave

end NR53.Branched.UpperFile
