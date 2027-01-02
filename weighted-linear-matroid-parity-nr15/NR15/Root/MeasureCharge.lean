import NR15.Root.MeasureBase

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

set_option maxHeartbeats 1000000 in
theorem Good.charge (f : m ≤ up N) (p : Fare.Peak R g W) (x : j ≤ k)
    (z₀ : W ≤ j*2+2*g+1) (t : i ≤ g*j) (w : R ≤ g^5 →
      (R:ℝ)*√(g:ℝ)+√(R:ℝ)*i ≤ 5*rootRate d 0 R g + √(R:ℝ)*k) :
    Fare.score (up N) (dark N R) (trials N R g) (pad N) m ε 
      (Fare.exponent (dark N R) R g (trials N R g) W) (g+4)
      (32*(up N*dark N R)) i ≤
    ((2:ℝ)^52 * 100000000000000000000000000) * cost N R g d k ε := by
  apply le_trans (Fare.bill h.basis p t)
  have u := (inflate (N:=N) (R:=R) (g:=g) (W:=W) (j:=Fare.repeated (dark N R) (trials N R g)
    (8*(g+4+i)) (8*(5+j)))).trans
      (mul_le_mul_of_nonneg_left (h.orig x z₀ w) (by positivity))
  have b := Nat.cast_le (α:=ℝ) |>.mpr (mark (G:=trials N R g) (Q:=dark N R) (H:=pad N) f)
  push_cast at b
  have q : 0 ≤ extraRate (up N) (dark N R) (pad N) ε := by
    unfold extraRate Band.factor
    positivity
  apply le_trans (mul_le_mul b (mul_le_mul (mul_le_mul_of_nonneg_left h.rate
    (by norm_num : (0:ℝ) ≤ 100000000000000000000000000)) u
      (by unfold Band.weight;positivity) (by positivity)) (by unfold Band.weight;positivity)
      (by positivity))
  unfold cost
  exact le_of_eq (by ring)

def coeff (C : ℝ) := (2:ℝ)^52 * 100000000000000000000000000 + 2^54 + 2*C + 4

theorem Good.bound {b₀ : ℝ} 
    (o : b₀ ≤ (2:ℝ)^52 * 100000000000000000000000000 * cost N R g d k ε +
      2^54 * cost N R g d k ε + 2*C * cost N R g d k ε) :
    b₀ + ↑(up N+1:ℕ) ≤ coeff C * cost N R g d k ε := by
  have p : (1:ℝ) ≤ up N := h.toScale.np.trans (Nat.cast_le.mpr (up_le _))
  unfold coeff
  push_cast
  linarith only [o,p,h.cost_one d k]

end NR15.Root.Measure
