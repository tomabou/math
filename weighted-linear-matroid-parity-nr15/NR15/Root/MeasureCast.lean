import NR15.Root.MeasureCharge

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

def constant (C : ℝ) := coeff C * 64^15

theorem constant_pos (hc : 0 < C) : 0 < constant C := by
  unfold constant coeff
  positivity

include h

theorem Good.cast (hc : 0 < C) (y : ε ≤ u) :
    coeff C * cost N R g d k ε ≤
      constant C * N * (logFactor N:ℝ)^15 * (R:ℝ)^u * Board.Phase.budget d R g k := by
  have f := constant_pos hc
  have q := zero_le_one.trans (h.one d k)
  have w := rpow_le_rpow_of_exponent_le h.toScale.rp y
  calc
    _ = constant C * N * (logFactor N:ℝ)^15 * (R:ℝ)^ε * Board.Phase.budget d R g k := by
      unfold constant cost pad
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (by positivity)) q

theorem Good.room_up (d : n ≤ N) : 2*n+1 ≤ up N := by
  apply le_trans _ (Nat.mul_le_mul_left N (pad_large N))
  have := h.toScale.pos
  have := h.room
  omega

end NR15.Root.Measure
