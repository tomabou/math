import NR15.Tier.CellPay
/-! The same branch envelope pays for the local edits and, later,
the probes from all the black rows of the global table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR15.Digit
open NR53.Phys.Bands.Level.Print (search search_pos)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {σ S : ℝ} {R N k m d : ℕ}

def ratio (σ : ℝ) (d R N : ℕ) (S : ℝ) :=
  (R:ℝ)^σ * ((logFactor (N+R):ℝ)^d + S)

structure Limit (x : Hand F) (R N : ℕ) (S : ℝ) : Prop where
  pos : 0 < pairs x
  bound : rows x + 1 ≤ R
  top : pairs x ≤ N
  wires : (file x).1 ≤ R
  find : search (board x) ≤ S

namespace Limit
variable (a : Limit x R N S)
include a

theorem r1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by have := a.bound;omega)
theorem s1 : 1 ≤ S := (search_pos _).trans a.find
theorem ratio_lo (l : 3/2 ≤ σ) (d : ℕ) : (R:ℝ)^(3/2:ℝ) ≤ ratio σ d R N S :=
  (Real.rpow_le_rpow_of_exponent_le a.r1 l).trans
    (le_mul_of_one_le_right (by positivity) (a.s1.trans (le_add_of_nonneg_left (by positivity))))

theorem sized (l : 3/2 ≤ σ) (d : ℕ) :
    (R:ℝ) ≤ ratio σ d R N S :=
  (Real.self_le_rpow_of_one_le a.r1 (by norm_num)).trans (a.ratio_lo l d)

theorem quarter {D : ℕ} (v : D ≤ 17*R) :
    Panel.rate D (rack x) (2*pairs x) ≤
      30634 * ((R:ℝ)^(3/2:ℝ)*pairs x) := by
  have b : rack x ≤ 17 * R := Nat.mul_le_mul_left _ a.bound
  have g : rows x ≤ 2*pairs x := extent x
  have e : (D:ℝ) + rack x ≤ 34*R := by
    exact_mod_cast (show D+rack x ≤ 34*R by omega)
  have f : (↑(2*pairs x:ℕ):ℝ) + rack x ≤ 53*pairs x := by
    exact_mod_cast (show 2*pairs x+rack x ≤ 53*pairs x by have := a.pos; unfold rack;omega)
  have w : (rack x:ℝ)^(1/2:ℝ) ≤ 17*(R:ℝ)^(1/2:ℝ) := by
    apply le_trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr b) (by norm_num))
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  apply le_trans (mul_le_mul (mul_le_mul e f (by positivity) (by positivity)) w
    (by positivity) (by positivity))
  have p : 0 < (R:ℝ) := lt_of_lt_of_le zero_lt_one a.r1
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add p,Real.rpow_one]
  exact le_of_eq (by ring)

theorem plot (l : 3/2 ≤ σ) (v : d ≥ 5) :
    expense x ≤ 30639 * (ratio σ d R N S * pairs x) := by
  have g : yard x ≤ 30634 * (ratio σ d R N S * pairs x) :=
    (a.quarter (Nat.mul_le_mul_left 17 a.bound)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a.ratio_lo l d) (by positivity))
        (by norm_num))
  have t : (↑(2*pairs x:ℕ):ℝ)+Builder.width (scene x) ≤ 5*pairs x := by
    change (↑(2*pairs x:ℕ):ℝ)+(↑(rows x+1:ℕ):ℝ) ≤ _
    exact_mod_cast (show 2*pairs x+(rows x+1) ≤ 5*pairs x by
      have := a.pos;have := extent x;omega)
  have r : (Builder.width (scene x):ℝ)^(3/2:ℝ) ≤ (R:ℝ)^σ :=
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr a.bound) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le a.r1 l)
  have c : (logFactor (Builder.limit (scene x)):ℝ)^5 ≤ (logFactor (N+R):ℝ)^d + S := by
    apply le_trans _ (le_add_of_nonneg_right (zero_le_one.trans a.s1))
    have le : Builder.limit (scene x) ≤ N+R := by
      change rows x+pairs x ≤ _
      have := a.bound;have := a.top;omega
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (logFactor_mono le)) 5).trans
      (pow_le_pow_right₀ (by exact_mod_cast logFactor_pos _) v)
  unfold expense Builder.work
  apply le_trans (add_le_add g (mul_le_mul (mul_le_mul t r (by positivity) (by positivity)) c
    (by positivity) (by positivity)))
  unfold ratio
  exact le_of_eq (by ring)

end Limit
end NR15.Tier.Deal
