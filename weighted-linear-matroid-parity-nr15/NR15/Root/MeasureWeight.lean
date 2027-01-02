import NR15.Root.MeasureGood
import NR15.Root.FareOverall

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
include h
theorem Good.setup (d k : ℕ) :
    (R:ℝ) * √(g:ℝ) ≤ Board.Phase.budget d R g k :=
  (rate_setup d g h.toScale.pos.le (le_refl _)).trans (le_add_of_nonneg_right (by positivity))

theorem Good.one (d k : ℕ) : 1 ≤ Board.Phase.budget d R g k := by
  refine le_trans ?_ (h.setup d k)
  have r : (1:ℝ) ≤ R := by exact_mod_cast h.toScale.pos.le
  have t : (1:ℝ) ≤ √(g:ℝ) := h.toScale.gs
  exact one_le_mul_of_one_le_of_one_le r t

theorem Good.orig (x : j ≤ k) (z₀ : W ≤ j*2+2*g+1) (w : R ≤ g^5 →
    (R:ℝ)*√(g:ℝ)+√(R:ℝ)*i ≤ 5*rootRate d 0 R g + √(R:ℝ)*k) :
    Band.weight R g W
      (Fare.repeated (dark N R) (trials N R g) (8*(g+4+i)) (8*(5+j))) ≤
      128 * Board.Phase.budget d R g k := by
  have u := rate_setup d g h.toScale.pos.le (le_refl (0:ℝ))
  have v := Board.Phase.sqrt_limit h.toScale
  have q : √(R:ℝ) ≤ √(R:ℝ)*g := le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast h.rounds)
  have p := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x) (sqrt_nonneg (R:ℝ))
  have y := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z₀) (sqrt_nonneg (R:ℝ))
  have c : 0 ≤ (R:ℝ)*√(g:ℝ) := by positivity
  have r : 0 ≤ √(R:ℝ)*k := by positivity
  unfold Band.weight Board.Phase.budget Fare.repeated
  simp only [h.early]
  push_cast at y
  split
  · push_cast;linarith only [u,v,q,p,y,c,r]
  next a =>
    push_cast
    linarith only [u,v,q,p,y,c,r,w (not_lt.mp a)]

end NR15.Root.Measure
