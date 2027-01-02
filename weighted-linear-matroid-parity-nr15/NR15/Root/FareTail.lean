import NR15.Root.FareScore
import NR15.Band.Totals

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

variable (basis : Basis N Q R g G H ε) (peak : Peak R g W)
variable {s r a d L b ℓ : ℕ} {u v C : ℝ}

include basis peak
theorem short_tail (p : G^5 < Q) :
    (Q:ℝ)^(exponent Q R g G W)*G ≤ √(Q:ℝ) := by
  have l := basis.posQ
  have h := basis.posG
  have w : (0:ℝ) < Q := by positivity
  rw [← Short.pow_level l h,← Real.rpow_add w,Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (Short.radix l).le
  unfold exponent
  split
  next x =>
    have a := Short.level_cap l h (by decide : 0 < 8) (basis.short x)
    have b := (Short.cross l h peak.pos).mp ((peak.small x).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.le_succ _).trans basis.extra) _)
        (Nat.pow_le_pow_left basis.span _)))
    unfold Short.price
    norm_num at a
    rcases max_choice (2+Short.level Q G/2) (3/2+Short.width Q W) with u|u <;>
      rw [u] <;> linarith
  have h := Short.level_cap l h (by decide : 0 < 5) p.le
  norm_num at h
  linarith

def repeated (Q G i j : ℕ) := if G^5 < Q then j else i

theorem tail_bound (w : i ≤ g*j) :
    (Q:ℝ)^(exponent Q R g G W)*i ≤ √(Q:ℝ)*repeated Q G i j := by
  by_cases x : G^5 < Q
  · rw [repeated,ite_eq_left x]
    have a : (i:ℝ) ≤ (G:ℝ)*j := by exact_mod_cast w.trans (Nat.mul_le_mul_right _ basis.span)
    refine le_trans (mul_le_mul_of_nonneg_left a (by positivity)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (short_tail basis peak x) (by positivity)
  have e := basis.setup peak
  rw [repeated,ite_eq_right x,(e.late (not_lt.mp x)).2,regular_price basis.posQ basis.posG]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr basis.limit)) (by positivity)

end NR15.Root.Fare
