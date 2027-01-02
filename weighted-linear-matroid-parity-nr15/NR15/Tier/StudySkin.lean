import NR15.Tier.StudyScaleRun
/-! Retain the complete physical surface, the marks, the frozen
index and the ranked matrix from the stationary reconstruction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Branched NR15.Digit NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {I : Type*} {δ : ℝ} {T : I → Stage F} {X : I → Digit.Frame F}

theorem pay_projection (d : 0 < δ) (h : ∀ i, Completed (T i) (X i)) :
    Paced F (fun i => issueAt (T i) (X i)) (fun i => Digit.skin (depot (reset (T i) (X i))))
      (fun i => time δ (T i) (X i)) (fun i => Flag.Renew.lag (X i)) := by
  let v := fun i => pageAt (T i) (X i)
  let q := fun i => issueAt (T i) (X i)
  let A := fun i => time δ (T i) (X i)
  let B := fun i => Flag.Renew.lag (X i)
  have g := fun i => (h i).stay.supported
  have r := fun i => (g i).ready
  have f := fun i => (g i).runs
  have k := fun i => (g i).valid
  have e := fun i => ((h i).stay.billing d).time
  have b : Budget A := fun i => (h i).stay.one d
  let Z := (Input F × Phase.Carry F) × Bare F
  have y : Paid F q v A :=
    ((show Fixed F (fun z : Z =>
      (((((z.1.1.rows+Phase.extra z.1.2+Phase.extra z.1.2,z.1.1.pairs+Phase.extra z.1.2),
        z.1.1.2),z.1.2.2.2.2),z.2),z.2.1.1)) by circuit).seq (fixed_channel F)).paid q b
  exact ((y.paced B).seq (((Restart.thinned_surface d v r f k).mono e).cap
    (fun i => ((h i).stay.billing d).read))).fst

theorem pay_skin {σ : ℝ} {d k : ℕ} (p : 3/2 < σ) (m : 2 ≤ k) (l : 1 ≤ d)
    (h : ∀ i, Thin (T i) (X i)) :
    Paced F (fun i => issueAt (T i) (X i)) (fun i => Digit.skin (depot (reset (T i) (X i))))
      (fun i => (T i).bill σ k) (fun i => (T i).limit d) := by
  have q : 0 < σ - 3/2 := by linarith
  have y := pay_projection q (fun i => (h i).cert)
  apply higher_reserve (y.grow (factor σ)
    (fun i => (h i).restart_rate q (by ring) m)) 72001
  intro i
  have b := radius_bound (T i)
  exact ((h i).cert.stay.lag_le b.1 b.2.2).trans (scaled_lag _ l)

end NR15.Tier.Study
