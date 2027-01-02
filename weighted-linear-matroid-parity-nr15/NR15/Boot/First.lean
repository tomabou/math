import NR15.Flag.Consent
import NR15.Flag.Fund
import NR53.FirstScale
import NR15.Tier.PrimeRegime

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boot

open NR53 NR15.Digit NR15.Flag NR15.Tier.Study Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {k n h j : ℕ} {σ δ : ℝ}

def big (t : Stage F) := 20*(t.pairs + t.rows*t.rows)
def start (t : Stage F) := Prune.run t (Prime.frame t)

theorem wide (t : Stage F) : Station.Shape t t.rows (big t) t.rows := by
  have q := Nat.le_mul_of_pos_right t.rows t.bounds.2.1
  exact ⟨q,by unfold big; omega,q,le_rfl⟩

theorem bulk (t : Stage F) : span t ≤ big t := by
  unfold span big
  have q := (wide t).rank
  omega

theorem starts (t : Stage F) : Station.Starts t (start t) t.rows (big t) t.rows := by
  have z := Prime.state t
  have u := Nat.mul_le_mul_left 200 (bulk t)
  have a : Station.State t (Prime.frame t) (big t) :=
    ⟨z.stored,z.sums,⟨z.small.mass.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ u) (logFactor_mono u)),
      z.small.lengths.trans (Nat.mul_le_mul_left _ (logFactor_mono u))⟩,z.prepared⟩
  have c := Prune.action z.prepared
  rw [Prime.read] at c
  exact ⟨wide t,a.trim,Cost.card_le_rows _,_,.more (.start t.prepared.valid) c⟩

theorem fit (d : 0 < δ) (q : Station.State t x n) (a : 0 < (t.read x).live.card)
    (all : Bool) : Station.State t (Station.finish d t x all) (span t) := by
  have v := radius_bound t
  have f := q.pass d a all
  have u : Station.State t (Station.pivot d t x all) (span t) :=
    ⟨f.stored,Renew.fresh_sums (m:=Chart.renew
       (Renew.page t x (Station.answer d t x all)) x.2.2),
      f.small v.1 v.2.2,Prune.after f q.prepared⟩
  exact u.trim.toState

theorem slim (d : 0 < δ) (t : Stage F) (j : ℕ) :
    Station.State t (Station.drive d t (start t) t.rows j) (span t) := by
  induction j with
  | zero => exact (Prime.state t).trim.toState
  | succ j ih =>
    have u := ((starts t).path d j).1
    have v := radius_bound t
    rw [Station.step_eq, Station.advance]
    split
    next e =>
      have z := of_decide_eq_true e
      unfold Station.step
      split
      · exact (ih.trimmed d z false v.1 v.2.2).toState
      next k =>
        have w : Station.Waiting d t (Station.drive d t (start t) t.rows j) (big t) :=
          ⟨u.trimmed,z,Bool.eq_false_iff.mpr k⟩
        exact fit d (w.after u.shape.rank u.shape.span) z (Station.wide t _)
    exact ih


end NR15.Boot
