import NR15.Root.HighExchange

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {c k : ℕ}
open NR15.Flag.Aux.Epoch (unit)
open NR15.Flag.Ordered.Bottom.Pass.Harbor

variable (t : Stage F)

theorem small_r : 2*t.rows+2 ≤ rank (size t) := by
  refine le_trans ?_ (high_rank t)
  unfold high
  omega

theorem small_n : 2*(t.pairs+t.rows)+2 ≤ total (size t) := by
  refine le_trans ?_ (wide_total t)
  unfold wide
  omega

theorem small_h : h₀ t ≤ radius (size t) := Nat.le_mul_of_pos_right _ (stretch_pos t)
theorem sized : Sized 4194304 (size t) := scaled _ le_rfl

variable (s : 0 ≤ δ) (k : ℕ)
include s
theorem base_rate :
    (total (size t):ℝ) * rank (size t) ≤ NR15.Flag.Aux.Epoch.rate δ k (size t) := by
  rw [NR15.Flag.Aux.Epoch.rate,Nat.cast_mul]
  exact le_mul_of_one_le_left (by positivity) ((sized t).cost s k)

theorem total_rate : (total (size t):ℝ) ≤ NR15.Flag.Aux.Epoch.rate δ k (size t) :=
  (le_mul_of_one_le_right (by positivity)
    (Nat.one_le_cast.mpr (sized t).positive)).trans (base_rate t s k)

theorem rank_rate : (rank (size t):ℝ) ≤ NR15.Flag.Aux.Epoch.rate δ k (size t) :=
  (Nat.cast_le.mpr (sized t).rows).trans (total_rate t s k)

theorem start_cost : t.bill (3/2) 0 ≤ reserve δ k (size t) := by
  have r : t.x.rows ≤ rank (size t) := by
    have a := small_r t
    unfold Stage.rows at a
    omega
  have n : t.x.pairs ≤ total (size t) := by
    have a := small_n t
    unfold Stage.pairs at a
    omega
  have h : Real.sqrt (t.x.rows:ℝ) ≤ radius (size t) := by
    refine le_trans ?_ (Nat.cast_le.mpr (small_h t))
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast ((show t.x.rows ≤ t.rows by unfold Stage.rows;omega).trans (h₀_lower t))⟩
  have p : (0:ℝ) < t.x.rows := Nat.cast_pos.mpr t.pos
  rw [Stage.bill,Digit.rate,pow_zero,mul_one,show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add p,Real.rpow_one,← Real.sqrt_eq_rpow,mul_comm _ (t.x.pairs:ℝ),←mul_assoc]
  exact mul_le_mul ((mul_le_mul (Nat.cast_le.mpr n) (Nat.cast_le.mpr r)
    (by positivity) (by positivity)).trans (base_rate t s k)) h
      (by positivity) (zero_le_one.trans ((sized t).ample s k))

theorem pay_try : Budget (fun t : Stage F => NR15.Flag.Aux.Epoch.rate δ k (size t)) :=
  fun t => (sized t).ample s k

theorem pay_start : Budget (fun t : Stage F => reserve δ k (size t)) :=
  fun t => ((sized t).ample s k).trans ((sized t).budget s k)

theorem use_rate : NR15.Flag.Aux.Epoch.rate δ k (size t) ≤ reserve δ k (size t) :=
  (sized t).budget s k

end NR15.Root.High
