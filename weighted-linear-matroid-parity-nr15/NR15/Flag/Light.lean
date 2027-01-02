import NR15.Flag.Renew
import NR53.StreamRateBuild
import NR53.StreakCycle
import NR53.HeightFactor

/-! Numerical bounds consumed by a charged restart. They hold directly
after a restart and again after a whole simultaneous motion. In
particular the bounds do not require that the motion have small
elapsed time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Renew
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
open NR53.Front NR53.Front.Archive
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {m : Chart.Marks F} {δ : ℝ} {N : ℕ}

def board (s : Digit.Frame F) := s.1.2.2.1.1

structure Fresh (s : Digit.Frame F) (N : ℕ) : Prop where
  span : Digit.width s ≤ N
  short : ∀ i, ((board s).2 i).2.1 ≤ N
  thin : Branched.branches (board s) ≤ N
  empty : ∀ i, ClearTail ((board s).2 i)

structure Small (s : Digit.Frame F) (N : ℕ) : Prop where
  mass : tickets (board s) ≤ 165*N*logFactor N
  lengths : logFactor (Roll.depth (unroll (board s))) ≤ 8*logFactor N

theorem Allowed.pristine (a : Allowed t s u) (w : 20*(t.pairs+t.rows) ≤ N) :
    Fresh (fresh t s u m) N := by
  have h : 10*Digit.width s ≤ N := by have z : Digit.width s ≤ 2*(t.pairs+t.rows) := a.initial.span; omega
  have x := (Restart.resumes a.initial.full a.initial.ordered (masks t u) a.changes).2.2.2.2
  change Digit.width (fresh t s u m) ≤ Digit.width s at x
  exact ⟨by omega,fun i => (a.depth i).trans h,a.branches.trans h,clear⟩

theorem Fresh.light (g : Fresh s N) (h : 1 ≤ N) (z : runsReady (board s)) :
    Small s N := by
  have l := (tickets_le _).trans ((Reader.Collect.Rapid.Good.count z).trans_le g.thin)
  have w : Restart.Short (board s) (1 * Rounds.increment N) := by
    rw [one_mul]
    exact fun i _ => (g.short i).trans (Nat.le_add_left _ _)
  exact ⟨l.trans ((by omega : N ≤ 165*N).trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))),
    (logFactor_mono (Nat.le_succ _)).trans (Rounds.depth_log w g.span h le_rfl)⟩

section
open Motion
variable {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ} {x : Motion.Task F}

theorem Fresh.moved (g : Fresh (frame x) N) (h : 2 ≤ N)
    (v : Fits A c e x) (l : Digit.Sums (frame x)) :
    Small (result x) N := by
  have w : Restart.Short (prep x) (Rounds.increment N) :=
    fun i _ => (g.short i).trans (Nat.le_add_left _ _)
  have b : (prep x).1.1.1.1.1 ≤ N := g.span
  have j : Restart.Short (endAt x) (2*Rounds.increment N) := by
    rw [two_mul]
    exact Rounds.step_short v.prepared w (horizon x) b
  have y : (endAt x).1.1.1.1.1 ≤ N := by rw [v.unchanged];exact g.span
  have k : logFactor (Roll.depth (unroll (board (result x)))) ≤ 8*logFactor N :=
    (logFactor_mono (Nat.le_succ _)).trans (Rounds.depth_log j y h le_rfl)
  have n := Rounds.compressed_move v.prepared (horizon x) b
  have t : Branched.branches (prep x) ≤ N := g.thin
  have f : Reader.Collect.funds (endAt x).1.1.1.1.1 (unroll (endAt x)) ≤ 10*N :=
    (Reader.Collect.funds_runs _ _).trans (n.trans ((Nat.add_le_add_right t _).trans_eq (by ring)))
  refine ⟨?_,k⟩
  have z : runsReady (board (result x)) := v.full.reader_ready (v.sums l)
  rw [ticket_value z]
  exact (min_le_right _ _).trans
    ((Nat.mul_le_mul f k).trans (by nlinarith))

end
end NR15.Flag.Renew

