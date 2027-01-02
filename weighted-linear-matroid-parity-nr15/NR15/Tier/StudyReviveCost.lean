import NR15.Tier.StudyRevive
/-! Retain the complete physical surface, the marks, the frozen
index and the ranked matrix from the stationary reconstruction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Branched NR15.Digit NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {I : Type*} {δ : ℝ} {T : I → Stage F} {X : I → Digit.Frame F}

abbrev issueAt (t : Stage F) (x : Digit.Frame F) := (t.input,panel x)
abbrev token (t : Stage F) (x : Digit.Frame F) := Restart.Wide.seed (pageAt t x)
abbrev assembled (t : Stage F) (x : Digit.Frame F) :=
  (panel (reset t x),ranked t x,token t x)

theorem pay_revival (d : 0 < δ) (h : ∀ i, Completed (T i) (X i)) :
    Paced F (fun i => issueAt (T i) (X i)) (fun i => assembled (T i) (X i))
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
  have p := Paid.input (F:=F) (a:=q) (T:=A)
  have m := (y.pair p.snd.snd.snd).seq
    (Chart.paid_whole v (fun i => (X i).2.2) f
      (fun i => ((h i).stay.prices d).1) (fun i => ((h i).stay.prices d).2))
  have w := (y.paced B).seq (((Restart.paid_surface d v r f k).mono e).cap
    (fun i => ((h i).stay.billing d).read))
  have a := y.seq (((Restart.paid_sparse_grid d v r f k).pair
    ((Restart.paid_rank_sparse d v r f k (fun i => (g i).sizes)).pair
      (Restart.whole_seed d v g))).mono e)
  have z := (p.snd.paced B)
  exact (((z.fst.fst.pair (z.fst.snd.fst.pair w)).pair (z.snd.fst.pair (m.paced B)))).pair
    (((a.fst.pair a.snd.fst).pair a.snd.snd).paced B)

end NR15.Tier.Study
