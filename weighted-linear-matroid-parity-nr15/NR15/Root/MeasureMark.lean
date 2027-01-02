import NR15.Root.MeasureGood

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

theorem tf (x : m ≤ up N) : TF.scale m + 3 ≤ 2^31 * pad N ^ 6 := by
  have w := (logFactor_mono (Nat.succ_le_succ x)).trans (log_up N)
  have z : logFactor (m+1)^6 ≤ pad N ^6 := Nat.pow_le_pow_left w 6
  have p := pow_pos (pad_pos N) 6
  unfold TF.scale
  omega

theorem mark (x : m ≤ up N) :
    Fare.markup (up N) Q G H m ≤ 2^42 * pad N ^ 7 := by
  have w : Haul.rounds (Band.kit (up N) Q G H) + 2 ≤ 16 * pad N := by
    change 2*(logFactor (up N)+1)+3+2 ≤ _
    have s := (logFactor_mono (Nat.le_succ _)).trans (log_up N)
    have := pad_large N
    omega
  refine le_trans (Nat.mul_le_mul w (tf x)) ?_
  rw [show 16 * pad N * (2^31 * pad N ^ 6) = 2^35 * pad N ^ 7 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

theorem gallery (N : ℕ) :
    Board.Gallery.factor (up N) (pad N) ≤ 2^42 * pad N ^ 7 := by
  have x := pad_large N
  have t : TF.scale (up N) + 1 ≤ 2^31 * pad N ^ 6 :=
    le_trans (by omega) (tf (N:=N) (m:=up N) le_rfl)
  have w := Nat.mul_le_mul (show pad N+1 ≤ 2 * pad N by omega) t
  rw [show 2 * pad N * (2^31 * pad N ^ 6) = 2^32 * pad N ^ 7 by ring] at w
  have y := pow_pos (pad_pos N) 7
  unfold Board.Gallery.factor Carrier.markup
  rw [mul_assoc 16]
  omega

end NR15.Root.Measure
