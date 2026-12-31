import NR53.RescanSize
import NR53.HeightFactor
import NR53.StreakCycle
import NR53.QuotaSource
import NR53.FleetHeight

/-! Measure decoding, recovery and exchange separately, using the active archive size. Each cost is evaluated at the particular state that enters the body. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open Phys.Reader
variable {N n : ℕ}

theorem Room.read (r : Room a s N) (k : ℕ) (e : 0 < δ) :
    Reading.bill k δ (query a s) ≤
      (fee k (call a s):ℝ)*Interval.rate δ a.2.1.1 N +
      4*Rounds.pageRate δ (a.2.1.1^12) N := by
  let x := query a s
  have g := r.row
  have l := r.span
  have z : 0 < a.2.1.1 := Nat.pos_of_ne_zero fun u => by rw [u] at g;simp at g
  have y : Rounds.supportExpense δ x ≤ Rounds.pageRate δ (a.2.1.1^12) N := by
    rw [page_eq z]
    exact target_le e z (by change 2*height s+1 ≤ _;omega)
      (by change 12*(width s+1) ≤ _;omega) r.scale
  have b : charge k δ (dispatch x.plan) (13*x.size) ≤
      (fee k (call a s):ℝ)*Interval.rate δ a.2.1.1 N := by
    exact mul_le_mul (Nat.cast_le.mpr (min_le_left _ _)) (Interval.rate_mono e
      (show a.2.1.1 ≤ a.2.1.1 from le_rfl) (by change 13*width s ≤ N;omega))
      (by unfold Interval.rate Route.multiplier;positivity) (by positivity)
  have p : Reading.bill k δ x = Rounds.baseExpense x +
      charge k δ (dispatch x.plan) (13*x.size) + Rounds.supportExpense δ x := by
    unfold Reading.bill Rounds.baseExpense Rounds.supportExpense
    ring
  have u : Rounds.baseExpense x ≤ 3*Rounds.pageRate δ (a.2.1.1^12) N := r.base e
  change Reading.bill k δ x ≤ _
  rw [p]
  linarith only [y,b,u]

/-! After any proper return, the next pass sees the compressed crossing archive. This bounds the opening cost even when many calls are made at the same numerical prices. -/
theorem Open.after_tickets (q : Open a A w L s) (v : Decoder k δ d) :
    tickets (update d a s).2.1.1 ≤ 10*width s := by
  have t := (q.next v).1
  have z : runsReady (update d a s).2.1.1 := t.full.reader_ready t.sums
  exact (tickets_le _).trans ((Collect.Rapid.Good.count z).trans_le
    ((Restart.resumed_branches (book d a s)).trans (q.full.tenfold q.ordered)))

def Light (s : State F) (N : ℕ) := tickets s.2.1.1 ≤ 152*N*logFactor N

theorem Room.thin (r : Room a s N) (q : Open a A w L s) (v : Decoder k δ d) :
    Light (update d a s) N := by
  apply (q.after_tickets v).trans
  have := r.span
  exact (by omega : 10*width s ≤ 152*N).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos N))

end NR53.Branched.Rescan
