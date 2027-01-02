import NR15.Tier.StudyRecord
import NR15.Tier.StudyRaw
import NR15.Digit.Scale

/-! The true depth may be much larger than the number of pairs.
The logarithmic depth and the number of run tickets are the only
stack parameters in a signed-digit invoice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR15.Digit NR53.Phase
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {σ : ℝ}

def span (t : Stage F) := 20*(t.pairs+t.rows)
def rank (t : Stage F) := 20*t.rows
def unit (σ : ℝ) (t : Stage F) := Digit.rate σ 2 (rank t) (span t)

structure Thin (t : Stage F) (x : Digit.Frame F) : Prop where
  cert : Completed t x
  small : Flag.Renew.Small x (span t)

theorem sup (t : Stage F) : 1 ≤ rank t ∧ rank t ≤ span t ∧ 1 ≤ span t ∧
    rank t ≤ 360*t.x.rows ∧ span t ≤ 360*t.x.pairs := by
  have := t.bounds
  unfold rank span
  omega

namespace Thin
variable (b : Thin t x) (s : 3/2 ≤ σ)
include b

theorem dims : Wire.Reader.bound (board (depot x)) ≤ rank t ∧
    Wire.Reader.bound (board (depot x)) + width (board (depot x)) ≤ span t := by
  have w : Digit.height x ≤ 2*t.rows := b.cert.openFrame.rows
  have h : Digit.width x ≤ 2*(t.pairs+t.rows) := b.cert.openFrame.span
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

theorem raw_bound : Wire.Reader.bill (board (depot x)) ≤ 24*unit σ t := by
  have r : 1 ≤ (rank t:ℝ) := by exact_mod_cast (sup t).1
  have a : (Wire.Reader.bound (board (depot x)):ℝ) ^ (5/2-1:ℝ) ≤ (rank t:ℝ)^σ :=
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr b.dims.1) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le r (by linarith))
  have m : 1 ≤ (logFactor (span t+rank t):ℝ) := by exact_mod_cast logFactor_pos _
  have v := b.search.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ m
    (by decide : 2 ≠ 0)) (by norm_num : (0:ℝ) ≤ 24))
  exact (mul_le_mul (mul_le_mul a (Nat.cast_le.mpr b.dims.2) (by positivity) (by positivity))
    v (zero_le_one.trans (Print.search_pos _)) (by positivity)).trans_eq (by unfold unit Digit.rate;ring)

theorem indexed_bound : indexed (depot x) ≤ 2649*unit σ t := by
  let L := logFactor (span t+rank t)
  have r : 1 ≤ (rank t:ℝ) := by exact_mod_cast (sup t).1
  have m : 1 ≤ (L:ℝ) := by exact_mod_cast logFactor_pos _
  have p : 1 ≤ (span t:ℝ) := by exact_mod_cast (sup t).2.2.1
  have q : 1 ≤ (rank t:ℝ)^σ := Real.one_le_rpow r (by linarith)
  have l : 1 ≤ unit σ t := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le q p) (one_le_pow₀ m)
  have h₀ : tickets (depot x) ≤ 165*span t*L :=
    b.small.mass.trans (Nat.mul_le_mul_left _ (logFactor_mono (Nat.le_add_right _ _)))
  have d : width (board (depot x)) ≤ span t*L :=
    ((Nat.le_add_left _ _).trans b.dims.2).trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  have y : 2*tickets (depot x)+width (board (depot x)) ≤ 331*span t*L := by
    rw [mul_assoc] at h₀ ⊢
    omega
  have j := (mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr y) (Nat.cast_le.mpr b.depth)
    (by positivity) (by positivity))
  refine (add_le_add l j).trans ?_
  have c : (span t:ℝ)*(L:ℝ)^2 ≤ unit σ t :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) q) (by positivity)
  change _ + (↑(331*span t*L:ℕ):ℝ)*↑(8*L:ℕ) ≤ _
  push_cast
  linarith

theorem invoice_bound (d : Mem ℕ) (a : Mem F) :
    invoice (depot x,d,a) ≤ 2673*unit σ t :=
  (add_le_add (b.raw_bound s) (b.indexed_bound s)).trans_eq (by ring)

end Thin
end NR15.Tier.Study
