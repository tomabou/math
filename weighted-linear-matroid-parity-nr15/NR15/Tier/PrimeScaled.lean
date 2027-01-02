import NR15.Tier.PrimeBound
/-! Translate the last regime's local allowance to a digit bill. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Late
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

open NR15.Flag
variable {δ ε : ℝ} {h b n C e : ℕ}


def multiple (σ : ℝ) (C : ℕ) := constant C * Digit.scale σ 72000 7

theorem major_bound (t : Stage F) : major (radius t) ≤ 72000*t.x.rows := by
  have v := radius_bound t
  have w := t.bounds
  unfold major
  omega

theorem cost (a : Station.Shape t (radius t) (span t) b) (s : 3/2 ≤ σ)
    (y : 3/2+δ+ε ≤ σ) (m : 7 ≤ k) (l : (↑(e+2:ℕ):ℝ) ≤ ↑C*(major (radius t):ℝ)^ε) :
    Station.allowance δ t (radius t) (span t) e ≤ ↑(multiple σ C)*t.bill σ k := by
  have w := Digit.rate_le 7 (show 0 ≤ σ by linarith) (major_bound t) (high_bound t).2.2
  rw [multiple,Nat.cast_mul,mul_assoc]
  exact (bound a y l).trans (mul_le_mul_of_nonneg_left
    (w.trans (mul_le_mul_of_nonneg_left (Digit.rate_mono t.pos le_rfl m) (by positivity))) (by positivity))

theorem paid_radius (s : 3/2 ≤ σ) (m : 2 ≤ k) :
    Paid F (Stage.input (F:=F)) radius (fun t => t.bill σ k) := by
  have r := Stage.pay_task (F:=F) (show 0 ≤ σ by linarith) k
  have b : Budget (fun t : Stage F => t.bill σ k) := fun t => t.budget (by linarith) k
  have y := r.fst.fst.fst
  have p : Paid F (Stage.input (F:=F)) (fun t => Nat.sqrt t.rows) (fun t => t.bill σ k) := by
    have q : Budget (fee σ (F:=F)) := fun t => room s t
    exact y.seq ((Ordinary.Route.SquareRoot.paid_sqrt F Stage.rows q
      (fun t => le_trans (by unfold span;norm_cast;omega) (covers s _))).grow _
        (fun t => allowance s t m))
  exact p.thenFixed (show Fixed F (fun z : ℕ => z+1) by circuit) b

end NR15.Digit.Late
