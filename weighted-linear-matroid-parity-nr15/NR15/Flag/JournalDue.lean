import NR15.Flag.JournalFee

/-! The physical width parameter is a fixed cap across the batch.
Every height-restricted task can be executed at its calculated fee. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

variable {x : Book F} {r : ℕ}

theorem enough (d : 0 ≤ δ) (h : Shape x n r) (u : 0 < w) (e : w*k+w ≤ depth x) :
    Replay.amount δ (input (x,w,k)) n c p (exponent x) ≤ fee δ x n r c w k p := by
  have a : count x w k ≤ r := (fewer x w k).trans (h.rows_le _ (by omega : w*k < depth x))
  have b : (1:ℝ) ≤ w := Nat.one_le_cast.mpr u
  have q : (count x w k:ℝ) * (w+1:ℝ) ≤ r*(2*w:ℝ) :=
    mul_le_mul (Nat.cast_le.mpr a) (by linarith) (by positivity) (by positivity)
  change (exponent x+1:ℝ)*((count x w k:ℝ)*(w+1:ℝ) +
      ((min (probes x).1 (count x w k):ℕ):ℝ)^δ *
      ((↑((probes x).1 * count x w k * (9*c+5) + 2*n*allowance x*(8*p)):ℝ)))
    ≤ _
  have z : ((min (probes x).1 (count x w k):ℕ):ℝ)^δ ≤ (min (probes x).1 r:ℝ)^δ := by
    apply Real.rpow_le_rpow (by positivity) _ d
    exact_mod_cast min_le_min le_rfl a
  apply (mul_le_mul_of_nonneg_left (add_le_add q
    (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg _))) (by positivity)).trans
  unfold fee dues labour copy side factor
  push_cast
  have t : 0 ≤ 3 * Merge.price r * (w:ℝ) := by unfold Merge.price; positivity
  linarith only [t]

end NR15.Flag.Journal
