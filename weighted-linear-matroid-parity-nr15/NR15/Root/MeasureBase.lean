import NR15.Root.MeasureRate
import NR15.Root.MeasureMark
import NR15.Root.MeasureWeight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Measure
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {s r a d L b ℓ : ℕ} {u v C : ℝ}
open NR15.Root.Board (Phase.budget)

variable (h : Good N R g ε)

open NR15.Cost

def cost (N R g d k : ℕ) (ε : ℝ) :=
  (pad N:ℝ)^15 * N * (R:ℝ)^ε * Board.Phase.budget d R g k

include h

theorem Good.cost_one (d k : ℕ) : (up N:ℝ) ≤ cost N R g d k ε := by
  have p : (1:ℝ) ≤ (R:ℝ)^ε := Real.one_le_rpow h.toScale.rp h.slack.le
  have t : (pad N:ℝ) ≤ (pad N:ℝ)^15 := le_self_pow₀ (pad_one N) (by decide)
  unfold cost up
  rw [Nat.cast_mul, mul_comm (N:ℝ)]
  exact ((mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) p)).trans
      (le_mul_of_one_le_right (by positivity) (h.one d k))

theorem Good.last (v : 0 ≤ C) :
    C * (R:ℝ)^(2+ε) * Real.sqrt (g+1) ≤ 2*C * cost N R g d k ε := by
  have r : 0 < (R:ℝ) := zero_lt_one.trans_le h.toScale.rp
  have x : √((g:ℝ)+1) ≤ 2*√(g:ℝ) := by
    have q : (g:ℝ)+1 ≤ 2^2 * g := by linarith only [h.toScale.gp]
    exact (sqrt_le_sqrt q).trans_eq (by rw [sqrt_mul (by positivity),sqrt_sq (by norm_num)])
  have t : (R:ℝ) ≤ (pad N:ℝ)^15*N :=
    (Nat.cast_le.mpr h.room).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (pad_one N)))
  unfold cost
  rw [Real.rpow_add r,Real.rpow_two]
  refine le_trans (mul_le_mul_of_nonneg_left x (by positivity)) ?_
  calc
    _ = 2*C * (R * (R:ℝ)^ε * ((R:ℝ)*√(g:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right t (by positivity)) (h.setup d k)
      (by positivity) (by positivity)) (by positivity)

theorem Good.phase (y : (b:ℝ) ≤
    4096*Mileage.unit (up N) R ε*Board.Phase.budget d R g k) :
    ((Board.Gallery.factor (up N) (pad N)*b:ℕ):ℝ) ≤
      (2:ℝ)^54 * cost N R g d k ε := by
  have p := zero_le_one.trans (h.one d k)
  have m := Nat.cast_le (α:=ℝ) |>.mpr (gallery N)
  push_cast at m
  have u := mul_le_mul m (y.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.miles (by norm_num : (0:ℝ) ≤ 4096)) p))
    (by positivity) (by positivity)
  rw [Nat.cast_mul]
  apply u.trans
  have w := pow_le_pow_right₀ (pad_one N) (by decide : 9 ≤ 15)
  unfold cost
  calc
    _ = (2:ℝ)^54 * ((pad N:ℝ)^9 * N * (R:ℝ)^ε * Board.Phase.budget d R g k) := by ring
    _ ≤ _ := by gcongr

end NR15.Root.Measure
