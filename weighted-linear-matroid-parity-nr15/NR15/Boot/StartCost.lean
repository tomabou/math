import NR15.Boot.First

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boot

open NR53 NR15.Digit NR15.Flag NR15.Tier.Study Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {k n h j : ℕ} {σ δ : ℝ}

theorem start_rate (t : Stage F) (s : 1 ≤ σ) (k : ℕ) :
    Prune.price t ≤ (288:ℕ)*(t.bill σ k) := by
  have u : 1 ≤ (t.x.rows:ℝ) := by exact_mod_cast t.pos
  have r := Real.self_le_rpow_of_one_le u s
  have l := one_le_pow₀ (show (1:ℝ) ≤ logFactor (t.x.pairs+t.x.rows)
    by exact_mod_cast logFactor_pos _) (n:=k)
  have q : (2*t.rows:ℕ)*(2*t.rows:ℕ) ≤ 288*(t.x.rows*t.x.pairs) := by
    obtain ⟨a,_,b,_⟩ := t.bounds
    nlinarith only [Nat.mul_le_mul b b, Nat.mul_le_mul_right t.x.rows a]
  unfold Prune.price Stage.bill rate
  refine le_trans (by exact_mod_cast q : (↑(2*t.rows:ℕ):ℝ)*↑(2*t.rows:ℕ) ≤
    (288:ℕ)*((t.x.rows:ℝ)*t.x.pairs)) ?_
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right r (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) l)) (by positivity)

theorem paid_start (s : 5/4 < σ) (k : ℕ) :
    Paid F (Stage.input (F:=F)) (fun t => Digit.bare (start t)) (fun t => t.bill σ k) :=
  (Prime.paid_record s k).seq ((Prune.paid id Prime.frame).grow 288
    (fun t => start_rate t (by linarith) k))

theorem paid_prepare (s : 5/4 < σ) (k : ℕ) :
    Paid F (Stage.input (F:=F)) (fun t => Station.source t (start t) t.rows)
      (fun t => t.bill σ k) := by
  have u := Stage.pay_task (F:=F) (show 0 ≤ σ by linarith) k
  exact (u.pair (paid_start s k)).pair u.fst.fst.fst


end NR15.Boot
