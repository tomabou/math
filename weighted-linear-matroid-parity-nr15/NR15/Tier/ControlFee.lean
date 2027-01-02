import NR15.Tier.Control
/-! A uniform per-pair bound for all the cells and their delay counters. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR15.Digit
open NR53.Phys.Bands.Level.Print (search search_pos)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {σ S : ℝ} {R N k m d : ℕ}

namespace Limit
variable (a : Limit x R N S) (l : 3/2 ≤ σ)
include a

theorem lag_cap (j : ℕ) : lag j (rows x) (pairs x) ≤ lag j R N :=
  Nat.pow_le_pow_left (logFactor_mono (Nat.add_le_add a.top (Nat.le_of_succ_le a.bound))) _

include l

theorem rate_cap (v : k ≤ d) :
    rate σ k (rows x) (pairs x) ≤ ratio σ d R N S * pairs x := by
  have g : (rows x:ℝ)^σ ≤ (R:ℝ)^σ :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.le_of_succ_le a.bound)) (by linarith)
  have t : (logFactor (pairs x+rows x):ℝ)^k ≤ (logFactor (N+R):ℝ)^d + S := by
    apply le_trans _ (le_add_of_nonneg_right (zero_le_one.trans a.s1))
    have b : pairs x+rows x ≤ N+R := Nat.add_le_add a.top (Nat.le_of_succ_le a.bound)
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (logFactor_mono b)) k).trans
      (pow_le_pow_right₀ (by exact_mod_cast logFactor_pos _) v)
  unfold rate ratio
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul g t (by positivity) (by positivity)) (by positivity)

theorem price_cap (h : Priced x) (p : 0 < rows x) (d : ℕ) :
    Sector.priceOut (Sector.format (data x)) ≤
      1152 * (ratio σ d R N S * pairs x) := by
  have e : (rows x:ℝ) ≤ (R:ℝ)^σ :=
    (Nat.cast_le.mpr (Nat.le_of_succ_le a.bound)).trans
      (Real.self_le_rpow_of_one_le a.r1 (by linarith))
  have t : search (board x) ≤ (logFactor (N+R):ℝ)^d + S :=
    a.find.trans (le_add_of_nonneg_left (by positivity))
  have u := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (show 0 ≤ (24:ℝ)*48 by norm_num)) (Nat.cast_nonneg (α:=ℝ) (pairs x))) t
    (zero_le_one.trans (search_pos _)) (by positivity)
  apply le_trans (h.prepare p).price_bound
  exact u.trans_eq (by unfold ratio;ring)

theorem cover (h : Priced x) (v : 5 ≤ d) (y : k+1 ≤ d) (w : m ≤ d) :
    branchFee σ k m x ≤ 31795 * (ratio σ d R N S * pairs x) := by
  have q : ((file x).1:ℝ) ≤ ratio σ d R N S * pairs x :=
    ((Nat.cast_le.mpr a.wires).trans (a.sized l d)).trans
      (le_mul_of_one_le_right ((zero_le_one.trans a.r1).trans (a.sized l d))
        (Nat.one_le_cast.mpr a.pos))
  have b : (if 0 < rows x then branchWork σ k m x else 0) ≤
      1155 * (ratio σ d R N S * pairs x) := by
    split
    next p =>
      have e := a.price_cap l h p d
      have r := a.rate_cap l (show 1 ≤ d by omega)
      have t := a.rate_cap l y
      have u := a.rate_cap l w
      unfold branchWork
      linarith only [e,r,t,u]
    exact mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans q)
  unfold branchFee
  linarith only [q,b,a.plot l v]

end Limit
end NR15.Tier.Deal
