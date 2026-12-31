import Rank2.Supply.Bound
import Rank2.Assembly.Polylog

/-! A single factor Z bounded by O(M^δ) will pay for all logarithms,
leading constants and exponent slack. The bookkeeping keeps k distinct
from M throughout the estimates. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}


def burden (m k : ℕ) : ℝ := (width m:ℝ) + (k:ℝ)^9

structure Scale (c : Pack) (δ : ℝ) (m k w : ℕ) (Z : ℝ) : Prop where
  large : 1 ≤ Z
  pos : 0 < k
  cap : (k:ℝ)^7 ≤ Z*width m
  sort : (w:ℝ) ≤ Z*width m
  read : 0 ≤ c.read
  update : 0 ≤ c.update
  read_le : c.read ≤ Z
  update_le : c.update ≤ Z
  solve_le : (c.solve:ℝ) ≤ Z
  depth : 2+(Nat.log 2 (2*m):ℝ) ≤ Z
  log : 6+(Nat.log 2 (slots k):ℝ) ≤ Z
  slack : (width (slots k):ℝ)^δ ≤ Z

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k

theorem one (m : ℕ) : 1 ≤ (width m:ℝ) := by unfold width; push_cast; linarith
theorem m_le (m : ℕ) : (m:ℝ) ≤ (width m:ℝ) := by unfold width; push_cast; linarith
theorem size (m k : ℕ) : (width m:ℝ) ≤ burden m k := le_add_of_nonneg_right (by positivity)
theorem nine (m k : ℕ) : (k:ℝ)^9 ≤ burden m k := le_add_of_nonneg_left (by positivity)
theorem first (m k : ℕ) : 1 ≤ burden m k := (one m).trans (size m k)
theorem input (m k : ℕ) : (m:ℝ) ≤ burden m k := (m_le m).trans (size m k)
theorem posU (m k : ℕ) : 0 ≤ burden m k := by unfold burden; positivity

variable (hs : Scale c δ m k w Z)
include hs

theorem nonneg : 0 ≤ Z := le_trans zero_le_one hs.large
theorem unit : 1 ≤ R := by exact_mod_cast hs.pos
theorem rpow (i j : ℕ) (hj : i ≤ j) : R^i ≤ R^j := pow_le_pow_right₀ hs.unit hj
theorem zpow (i j : ℕ) (hj : i ≤ j) : Z^i ≤ Z^j := pow_le_pow_right₀ hs.large hj
theorem small {i : ℕ} (hi : i ≤ 9) : R^i ≤ U := (hs.rpow i 9 hi).trans (nine m k)
theorem narrow {i : ℕ} (hi : i ≤ 7) : R^i ≤ Z*M := (hs.rpow i 7 hi).trans hs.cap

theorem one_mul (j : ℕ) : 1 ≤ Z^j := one_le_pow₀ hs.large
theorem one_k (j : ℕ) : 1 ≤ R^j := one_le_pow₀ hs.unit
theorem wider : M ≤ Z*M := le_mul_of_one_le_left (by positivity) hs.large
theorem bigger : U ≤ Z*U := le_mul_of_one_le_left (posU ..) hs.large

theorem slotWidth : (width (History.slots k):ℝ) ≤ 65*R^4 := by
  unfold width History.slots
  push_cast
  linarith only [hs.one_k 4]

theorem square : (width (k^2):ℝ) ≤ 2*R^2 := by
  unfold width
  push_cast
  linarith only [hs.one_k 2]

end Scale
end Rank2.Local.Improve

