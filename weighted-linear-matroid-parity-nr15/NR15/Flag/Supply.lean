import NR15.Flag.Extent
import NR53.LaneStock

/-! Supply bounds for the exceptional-region call. These estimates use
only the dimensions of the fresh stationary restart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Phys NR53.Phys.Uncut
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {h n b k : ℕ} {d : 0 < δ}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {H N K B : I → ℕ}

def jobAt (t : Digit.Stage F) (s : Digit.Frame F) := job t (freshen t s)
def gridAt (t : Digit.Stage F) (s : Digit.Frame F) := Renew.order t s s.1.1
def high (t : Digit.Stage F) (s : Digit.Frame F) := Window.height (jobAt t s) 1
def long (t : Digit.Stage F) (s : Digit.Frame F) := Window.columns (jobAt t s) 1

variable (q : Waiting d t s n) (z : Shape t h n b)
theorem high_lo (t : Digit.Stage F) (s : Digit.Frame F) :
    t.rows+1 ≤ high t s := by
  change t.rows+1 ≤ 20*(Digit.height (freshen t s)+1)+t.rows+1*1
  omega

include q
theorem Waiting.eligible : Events.Eligible (jobAt t s) := by
  obtain ⟨_,_,a⟩ := q.prepared.sites
  exact a.eligible

theorem Waiting.equip :
    Window.Equipped (jobAt t s) (gridAt t s) (high t s) (long t s) 1 :=
  Window.equip q.prepared.valid q.board.grid Nat.one_pos q.eligible.toBounded
    (q.current.stay.rank (m:=Chart.renew (page t s s.1.1) s.2.2))

include z
theorem Waiting.high_le : high t s ≤ 100*(h*h) := by
  change 20*(Digit.height (freshen t s)+1)+t.rows+1*1 ≤ _
  have l : Digit.height (freshen t s) ≤ 2*t.rows := q.prepared.stored.rows
  have w := t.bounds.2.1
  have r := z.rank
  omega

theorem Waiting.long_le : long t s ≤ 200*n := by
  change 20*(Digit.width (freshen t s)+1)+t.rows+1*1 ≤ _
  have l : Digit.width (freshen t s) ≤ 2*(t.pairs+t.rows) := q.prepared.stored.span
  have w := t.bounds.2.1
  have r := z.rank
  have p := z.span
  omega

theorem Waiting.stock : Window.Stock (jobAt t s) (200*n) := by
  have x := q.current.stay.fresh z.rank z.span
  have a := q.current.stay.supported
  have p : 200*n ≤ 10*(200*n) := by omega
  refine ⟨x.empty,x.thin.trans p,fun i => ?_,fun i => (x.short i).trans p⟩
  refine (Refill.Fast.ink_resume (y:=page t s s.1.1) a.valid a.ready.1 i).trans ?_
  change 6*Digit.height s+2 ≤ 12*t.rows+2
  have l : Digit.height s ≤ 2*t.rows := q.current.stored.rows
  omega

theorem Waiting.axes (u : b ≤ k) :
    (Digit.width (freshen t s):ℝ) ≤ rate δ h n k := by
  refine le_trans (Nat.cast_le.mpr ?_) (z.room d (z.solid.trans_le u))
  have l : Digit.width (freshen t s) ≤ 2*(t.pairs+t.rows) := q.prepared.stored.span
  have p := z.span
  have r := z.rank
  have v := t.bounds.2.1
  exact (show Digit.width (freshen t s) ≤ 2*n by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

end NR15.Flag.Station

