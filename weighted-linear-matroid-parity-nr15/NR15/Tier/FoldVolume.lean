import NR15.Tier.FoldIssued
/-! Saturation never changes the dimensions. Its per-axis height
grows by a quadratic additive term independent of the horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase
open NR53.Phys.Bands
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {y : Cabinet F × Grid F}
  {σ : ℝ} {k : ℕ}

namespace Witness
variable (h : b.One a)
include h

theorem shape_unchanged :
    Level.width (arrival t x a) = Digit.width x ∧
    Level.count (arrival t x a) = Digit.height x :=
  ⟨congrArg Prod.fst (b.walk a h).finished.2.2,congrArg Prod.snd (b.walk a h).finished.2.2⟩

theorem growth (g : Flag.Renew.Fresh x (span t)) :
    logFactor (heightSum (arrival t x a)+1) ≤ 8*logFactor (span t+rank t) := by
  let z := Branched.close (arrival t x a) (fun _ => 0)
  have e : z.1.1.1.1.1 = Digit.width x := (shape_unchanged h).1
  have w : z.1.1.1.1.1 ≤ span t := e.trans_le g.span
  have m : b.n ≤ span t := b.q.filed.length.symm.trans_le g.span
  have k : Restart.Short z (2*Rounds.increment (span t)) := by
    rw [two_mul]
    intro i u
    rw [e] at u
    have v := (b.walk a h).height ⟨i,u.trans_eq b.q.filed.length⟩
    exact v.trans (Nat.add_le_add ((g.short i).trans (Nat.le_add_left _ _)) (Rounds.inc_le m))
  have r : 2 ≤ span t := by have := t.bounds; unfold span;omega
  exact (Rounds.depth_log k w r le_rfl).trans
    (Nat.mul_le_mul_left _ (logFactor_mono (Nat.le_add_right _ _)))

theorem dimensions (p : Level.Sound b.n (arrival t x a)) :
    let v := arrival t x a
    let w := Fold.book v
    Fold.Wave.rows w ≤ rank t ∧ Fold.Wave.cols w ≤ span t ∧
    Level.capacity v ≤ rank t ∧ Level.width v + Level.count v + 1 ≤ span t := by
  have d := Fold.cap p
  have r : Digit.height x ≤ 2*t.rows := b.cert.openFrame.rows
  have l : Digit.width x ≤ 2*(t.pairs+t.rows) := b.cert.openFrame.span
  obtain ⟨i,j⟩ := shape_unchanged h
  have := t.bounds
  dsimp only [Fold.Wave.rows,Fold.Wave.cols,Fold.book,Fold.thin_count,Fold.thin_width]
  unfold Level.capacity rank span at *
  omega

omit h in
theorem fee_covered (v₀ : Cabinet F) (s : 3/2 ≤ σ)
    (a₁ : Fold.Wave.rows (Fold.book v₀) ≤ rank t)
    (a₂ : Fold.Wave.cols (Fold.book v₀) ≤ span t)
    (a₃ : Level.capacity v₀ ≤ rank t)
    (a₄ : Level.width v₀ + Level.count v₀ + 1 ≤ span t)
    (depth : logFactor (heightSum v₀+1) ≤ 8*logFactor (span t+rank t)) :
    Fold.Wave.fee σ v₀ ≤ fee σ t := by
  have q : 1 ≤ (rank t:ℝ) := by exact_mod_cast (sup t).1
  have j : 1 ≤ (logFactor (span t+rank t):ℝ) := by exact_mod_cast logFactor_pos _
  have s₀ : 0 ≤ σ := by linarith
  have w : wideTime (σ+1) (Fold.Wave.rows (Fold.book v₀))
      (Fold.Wave.cols (Fold.book v₀)) ≤ unit σ t := by
    rw [wideTime,add_sub_cancel_right]
    exact (mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr a₁) s₀)
      (Nat.cast_le.mpr a₂) (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ j))
  have b₀ : (rank t:ℝ) ≤ (rank t:ℝ)^σ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le q
      (show 1 ≤ σ by linarith)
  have v : Level.rate v₀ ≤ 8*unit σ t := by
    have e : Level.scanRate v₀ ≤ (span t:ℝ) := by
      unfold Level.scanRate;exact_mod_cast a₄
    have m : (logFactor (heightSum v₀+1):ℝ) ≤
        8*(logFactor (span t+rank t):ℝ)^2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ j
        (by decide : 2 ≠ 0)) (by norm_num : (0:ℝ) ≤ 8))
      exact_mod_cast depth
    refine (mul_le_mul ((Nat.cast_le.mpr a₃).trans b₀) (mul_le_mul m e
      (zero_le_one.trans (Level.scan_ge _)) (by positivity)) (by
        unfold Level.scanRate;positivity) (by positivity)).trans_eq ?_
    unfold unit Digit.rate
    ring
  have u : 0 ≤ unit σ t := by unfold unit Digit.rate;positivity
  exact (add_le_add v w).trans (by unfold fee;linarith)

theorem volume_fee (p : Level.Sound b.n (arrival t x a)) (g : Flag.Renew.Fresh x (span t))
    (s : 3/2 ≤ σ) :
    Fold.Wave.fee σ (arrival t x a) ≤ fee σ t := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := dimensions h p
  exact fee_covered _ s a₁ a₂ a₃ a₄ (growth h g)

end Witness
end NR15.Tier.Study
