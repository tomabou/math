import FastLDMI.Global.Join.Profiles
import FastLDMI.Tier.Balance.Depth

/-! # The slowly growing margin factors -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

def ratio (n : ℕ) := 300 * bits n
def degreeScale (D n : ℕ) := (parameters n D).2.2.2.1

theorem ratio_ok (n : ℕ) : 100*(Tier.Balance.depth n+1) ≤ ratio n := by
  have := bits_pos n
  unfold Tier.Balance.depth ratio
  omega

def slack (D n : ℕ) := Margin.slack (ratio n) (degreeScale D n)
def bump (D n : ℕ) := Margin.multiplier n D (ratio n) (degreeScale D n)

def exponent (D : ℕ) := 1/(D:ℝ)

theorem slack_positive (h : 0 < D) (p : 0 < N) : 0 < slack D N := by
  have c := chosen p h
  have v := c.bound.spos
  rw [c.ratio] at v
  exact Nat.mul_pos (by decide) v

namespace Series
theorem ratios : Series ratio 0 := logarithm.factor 300

theorem scale (h : 0 < D) : Series (degreeScale D) (exponent D) :=
  ⟨0,2,fun _ p => Profile.roof h (chosen p h).roof⟩

theorem stretch (h : 0 < D) :
    Series (fun n => Margin.stretch (ratio n) (degreeScale D n)) (exponent D) :=
  (ratios.left (scale h)).factor 8

theorem margin (h : 0 < D) : Series (Global.slack D) (exponent D) :=
  (stretch h).factor 1024

theorem bump_ok (h : 0 < D) : Series (bump D) (exponent D) := by
  have x := ((logarithm.constant 2).left ((stretch h).factor (128*(D+1)+1))).constant 1
  exact x.together (((ratios.logPow D).factor 4).extend x.nonneg)

end Series

theorem choose_degree (h : 0 < ε) :
    ∃ D, 0 < D ∧ 2*(ε/8+exponent D) < ε := by
  obtain ⟨D,w⟩ := exists_nat_gt (8/ε)
  have b : 0 < (D:ℝ) := (show 0 < 8/ε by positivity).trans w
  have x : 1/(D:ℝ) < ε/8 :=
    (div_lt_div_iff₀ b (by norm_num : (0:ℝ)<8)).mpr
      (by have := (div_lt_iff₀ h).mp w; nlinarith)
  exact ⟨D,by exact_mod_cast b,by unfold exponent; linarith⟩

end
end FastLDMI.Global
