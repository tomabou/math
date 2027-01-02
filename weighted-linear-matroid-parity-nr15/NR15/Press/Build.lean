import NR15.Press.Ready

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Phys NR53.Phys.Uncut NR53.Ordinary
open NR53.Substitute.Pool NR15.Flag NR15.Flag.Renew Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D w : ℕ}
  {T : ι → Digit.Stage F} {X : ι → Digit.Frame F} {U : ι → Ordinary.Answer}
  {H P R Q : ι → ℕ} {B : ι → ℝ}

theorem Ready.grant (q : Ready δ t s u m k n D) :
    ∃ b, Grant δ (page t s u) m n k b (bill δ m k n) := by
  obtain ⟨b,g⟩ := q.setup
  have a := q.allowed
  exact ⟨_,Press.invoice a.initial.full a.initial.ordered (masks t u) a.changes a.sums g⟩

theorem Ready.lag (q : Ready δ t s u m k n D) : readFactor (page t s u) ≤ logFactor n := by
  have p := q.allowed
  have f := (p.billing q.extra).read
  have a : Digit.height s ≤ 2*t.rows := p.initial.rows
  have b := q.rank
  have c := q.size
  exact f.trans (logFactor_mono (show 6*Digit.height s+2 ≤ n by omega))

theorem pay_page (g : ∀ i, Ready δ (T i) (X i) (U i) (H i) (Q i) (P i) (R i)) :
    Paid F (fun i => input (T i) (X i) (U i))
      (fun i => limited (page (T i) (X i) (U i)))
      (fun i => bill δ (H i) (Q i) (P i)) :=
  (fixed_channel F).paid _ (fun i => (Classical.choose_spec (g i).grant).compile.one)

set_option maxHeartbeats 1100000 in
theorem pay_bare (p : 0 < δ)
    (g : ∀ i, Ready δ (T i) (X i) (U i) (H i) (Q i) (P i) (R i)) :
    Paced F (fun i => input (T i) (X i) (U i))
      (fun i => Digit.bare (turn (T i) (X i) (U i)))
      (fun i => bill δ (H i) (Q i) (P i)) (fun i => logFactor (P i)) := by
  let y := fun i => input (T i) (X i) (U i)
  let b := fun i => bill δ (H i) (Q i) (P i)
  let l := fun i => logFactor (P i)
  have f := pay_page g
  choose B u using fun i => (g i).grant
  have e := Paid.input (F:=F) (a:=y) (T:=b)
  have t := (f.pair e.fst.snd.snd.snd).seq (Chart.paid_renew _ _ (fun i => (u i).old.runs)
    (fun i => (u i).openTime) (fun i => (u i).compile.pairs))
  have m := (f.paced l).seq ((snapshot p u).cap (fun i => (g i).lag))
  have j := (e.snd.pair e.fst.snd.fst.snd.fst).paced l
  exact (j.fst.pair (j.snd.pair m)).pair ((e.fst.snd.snd.fst.pair t).paced l)


end NR15.Press
