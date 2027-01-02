import NR15.Tier.StudyScale
/-! The stationary restart needs one logarithmic delay and at
most two extra powers of the logarithm in the work estimate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Branched NR15.Digit NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {I : Type*} {δ σ : ℝ} {T : I → Stage F} {X : I → Digit.Frame F} {k d : ℕ}

theorem Thin.wide (a : Thin t x) : Renew.Small x (volume t) := by
  have p : span t ≤ volume t := by unfold volume;omega
  exact ⟨a.small.mass.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ p) (logFactor_mono p)),
    a.small.lengths.trans (Nat.mul_le_mul_left _ (logFactor_mono p))⟩

def factor (σ : ℝ) := 1000000000 * Digit.scale σ 72000 2

theorem Thin.restart_rate (a : Thin t x) (y : 0 < δ) (e : σ = 3/2+δ) (m : 2 ≤ k) :
    Renew.time δ t x ≤ ↑(factor σ)*t.bill σ k := by
  have b := radius_bound t
  have z : 0 < radius t := Nat.succ_pos _
  have h := a.cert.stay.rate b.1 b.2.2 a.wide (Nat.le_mul_of_pos_right _ z) y
  have u := scaled_bill (radius t) (span t) δ z
  rw [← e] at u
  have v := high_bound t
  have q := Digit.rate_le 2 (show 0 ≤ σ by linarith) v.2.1 v.2.2
  rw [factor,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact (h.trans u).trans (mul_le_mul_of_nonneg_left
    (q.trans (mul_le_mul_of_nonneg_left (Digit.rate_mono t.pos le_rfl m) (by positivity))) (by positivity))

theorem pay_reset (p : 3/2 < σ) (m : 2 ≤ k) (l : 1 ≤ d)
    (h : ∀ i, Thin (T i) (X i)) :
    Paced F (fun i => issueAt (T i) (X i)) (fun i => assembled (T i) (X i))
      (fun i => (T i).bill σ k) (fun i => (T i).limit d) := by
  have q : 0 < σ - 3/2 := by linarith
  have y := pay_revival q (fun i => (h i).cert)
  apply higher_reserve (y.grow (factor σ)
    (fun i => (h i).restart_rate q (by ring) m)) 72001
  intro i
  have b := radius_bound (T i)
  exact ((h i).cert.stay.lag_le b.1 b.2.2).trans (scaled_lag _ l)

end NR15.Tier.Study
