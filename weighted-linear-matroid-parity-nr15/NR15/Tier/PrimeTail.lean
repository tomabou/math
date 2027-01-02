import NR15.Tier.PrimeClose
/-! The printed directory and each output cell fit in the
logarithmic search allowance of the completed frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Close
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

structure CompactEnd (t : Stage F) (x : Digit.Frame F) : Prop where
  cert : Ending t x
  small : Flag.Renew.Small x (span t)

open NR53.Phys.Bands.Level
namespace CompactEnd
variable (b : CompactEnd t x) (s : 3/2 ≤ σ)
include b

theorem dims : Tier.Wire.Reader.bound (board (depot x)) ≤ rank t ∧
    Tier.Wire.Reader.bound (board (depot x)) + Level.width (board (depot x)) ≤ span t := by
  have w : Digit.height x ≤ 2*t.rows := b.cert.stored.rows
  have h : Digit.width x ≤ 2*(t.pairs+t.rows) := b.cert.stored.span
  have := t.bounds
  change 6*Digit.height x + 4 ≤ _ ∧ 6*Digit.height x + 4 + Digit.width x ≤ _
  unfold rank span
  omega

theorem depth : logFactor (heightSum (board (depot x))) ≤ 8*logFactor (span t+rank t) :=
  b.small.lengths.trans (Nat.mul_le_mul_left _ (logFactor_mono (Nat.le_add_right _ _)))

theorem search : Print.search (board (depot x)) ≤ 24*(logFactor (span t+rank t):ℝ) := by
  unfold Print.search
  norm_cast
  by_cases e : heightSum (board (depot x)) = 0
  · rw [e]
    have q := logFactor_pos (span t+rank t)
    have u : logFactor (0+1) ≤ 3 := by decide
    omega
  exact (logFactor_scale (show heightSum (board (depot x)) + 1 ≤
    2*heightSum (board (depot x)) by omega)).trans (by have := b.depth;omega)

include s

theorem raw_bound : Tier.Wire.Reader.bill (board (depot x)) ≤ 24*unit σ t := by
  have r : 1 ≤ (rank t:ℝ) := by exact_mod_cast (sup t).1
  have a : (Tier.Wire.Reader.bound (board (depot x)):ℝ) ^ (5/2-1:ℝ) ≤ (rank t:ℝ)^σ :=
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr b.dims.1) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le r (by linarith))
  have m : 1 ≤ (logFactor (span t+rank t):ℝ) := by exact_mod_cast logFactor_pos _
  have v := b.search.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ m
    (by decide : 2 ≠ 0)) (by norm_num : (0:ℝ) ≤ 24))
  exact (mul_le_mul (mul_le_mul a (Nat.cast_le.mpr b.dims.2) (by positivity) (by positivity))
    v (zero_le_one.trans (Print.search_pos _)) (by positivity)).trans_eq (by unfold unit Digit.rate;ring)


end CompactEnd

namespace TerminalWork
open Branched.Tight
variable (s : 3/2 ≤ σ)

theorem area (u : CompactEnd t x) :
    (Branched.Tight.height (parts t x):ℝ)+1 ≤ 2*(rank t:ℝ) ∧
    (Branched.Tight.width (parts t x):ℝ)+1 ≤ 2*(span t:ℝ) := by
  have q := range u.cert
  have h : t.x.rows ≤ t.rows := by unfold Stage.rows;omega
  have l : t.x.pairs ≤ t.pairs := Nat.le_add_right _ _
  have := t.bounds
  change (↑(t.x.rows+(parts t x).2.2.1+(parts t x).2.2.1:ℕ):ℝ)+1 ≤ _ ∧
    (↑(2*(t.x.pairs+(parts t x).2.2.1):ℕ):ℝ)+1 ≤ _
  unfold rank span
  norm_cast
  omega

include s

theorem read (u : CompactEnd t x) : Level.rate (board (depot x)) ≤ fee σ t :=
  (Tier.Wire.Reader.charge _).trans ((u.raw_bound s).trans
    (le_trans (show 24*unit σ t ≤ 24*unit σ t from le_rfl)
      (mul_le_mul_of_nonneg_right (by norm_num : (24:ℝ) ≤ 2673)
        (by unfold unit Digit.rate;positivity))))

theorem pay_grid (u : CompactEnd t x) : priceOut (parts t x) ≤ fee σ t := by
  obtain ⟨a,b⟩ := area u
  have r : (1:ℝ) ≤ rank t := by exact_mod_cast (sup t).1
  have l : (1:ℝ) ≤ logFactor (span t+rank t) := by exact_mod_cast logFactor_pos _
  have i := a.trans (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_one_le r (show 1 ≤ σ by linarith)) (by norm_num : (0:ℝ) ≤ 2))
  have g := u.search.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ l
    (by decide : (2:ℕ) ≠ 0)) (by norm_num : (0:ℝ) ≤ 24))
  have j := mul_le_mul b g (zero_le_one.trans (Level.Print.search_pos _)) (by positivity)
  have z := mul_le_mul i j (zero_le_one.trans (line_bound (parts t x))) (by positivity)
  refine z.trans (le_trans (b:=96*unit σ t) ?_ ?_)
  · unfold unit Digit.rate; exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_right (by norm_num : (96:ℝ) ≤ 2673)
    (by unfold unit Digit.rate;positivity)

theorem sizes (t : Stage F) :
    (t.x.rows:ℝ) ≤ fee σ t ∧ (t.x.pairs:ℝ) ≤ fee σ t ∧
    (↑(2*t.x.pairs:ℕ):ℝ) ≤ fee σ t := by
  have h : t.x.rows ≤ t.rows := by unfold Stage.rows;omega
  have l : t.x.pairs ≤ t.pairs := Nat.le_add_right _ _
  have a := covers s t
  exact ⟨le_trans (by unfold span;norm_cast;omega) a,le_trans (by unfold span;norm_cast;omega) a,
    le_trans (by unfold span;norm_cast;omega) a⟩

end TerminalWork
end NR15.Digit.Close
