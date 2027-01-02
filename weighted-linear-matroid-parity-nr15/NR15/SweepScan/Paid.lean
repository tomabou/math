import NR15.SweepScan.Claim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

theorem pay_all (s : ι → Draft F)
    (v : ∀ i, Sound (s i).1)
    (g : ∀ i, Fit (s i).1 (s i).2.1 (s i).2.2)
    (u : ∀ i, (ticket (s i).1 (s i).2.2:ℝ) ≤ T i) :
    Paid F s (fun i => scanAll (s i).1) T := by
  have j (i) : ((s i).1.1.1:ℝ) + 1 + (s i).1.1.2 ≤ T i := by
    apply le_trans _ (u i)
    exact_mod_cast less _ _
  have b : Budget T := fun i => by linarith [j i,Nat.cast_nonneg (α:=ℝ) (s i).1.1.1,Nat.cast_nonneg (α:=ℝ) (s i).1.1.2]
  have p (i) : ((s i).1.1.1:ℝ)+1 ≤ T i := by linarith [j i,Nat.cast_nonneg (α:=ℝ) (s i).1.1.2]
  have q (i) : ((s i).1.1.2:ℝ) ≤ T i := by linarith [j i,Nat.cast_nonneg (α:=ℝ) (s i).1.1.1]
  have e := (pay_open s b p q).pair (fix_fuel.paid _ b)
  have z := e.seq ((Pool.loop.pull (fun i => program (v i) (g i))).mono
    (fun i => le_trans (by
      change (total (s i).1 (s i).2.1 (s i).2.2 (setup (s i).1) (start (s i).1):ℝ)+1 ≤ _
      exact_mod_cast total_le (g i) _ _) (u i)))
  have y := z.fst.fst.pair (z.fst.snd.snd.fst.pair z.snd.fst)
  exact (y.seq (pay_up _ b (fun i => by
    change ((s i).1.1.1:ℝ) ≤ _
    linarith [p i]))).congr (fun i => up_down (g i) (course_flat (g i) le_rfl))


end NR15.Rake
