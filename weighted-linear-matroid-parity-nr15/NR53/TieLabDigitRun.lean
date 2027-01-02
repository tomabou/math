import NR53.TieLabDigitRunner
import NR53.RoundsOpen

/-! Compute the common ruler from the unpacked trial. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (t : Phase.Trial F)
    (e : Guard.Kit F δ) (z : Solver F δ)

theorem pay_root (g : 0 < δ) :
    Paid F Phase.Trial.input (root (F:=F)) (Rounds.opening δ) := by
  have h := (Rounds.square_open (F:=F) g).budget
  have x := (Rounds.initial_cost (F:=F) g).fst.fst.fst.fst
  have p := x.thenFixed (((Fixed.num 28).times Fixed.var).inc (.num 5)) h
  apply p.seq
  apply (Interval.paid_scale (F:=F) _).mono
  intro i
  have a := i.line_le (show 28*i.task.1.rows+5+1 ≤ i.maxSpan by
    have := i.starts.pos
    unfold Trial.maxSpan spanSize
    omega)
  rw [Nat.cast_add,Nat.cast_one] at a
  exact a.trans (i.input_le g)

/-! Connect the initial dictionary to the outer digit loop. -/
theorem pay_first (g : 0 < δ) :
    Paid F Phase.Trial.input (fun i : Phase.Trial F => (first i).read) (Rounds.opening δ) := by
  have h := (Rounds.square_open (F:=F) g).budget
  have p := Rounds.initial_cost (F:=F) g
  have m := ((Fixed.bit false).empty.paid Phase.Trial.input h).pair p.snd.snd.fst
  have s := p.fst.fst.fst.fst.pair
    (p.fst.fst.fst.snd.pair (p.fst.snd.fst.pair (pay_root g)))
  exact p.fst.fst.snd.snd.pair (s.pair
    (m.pair (p.snd.fst.pair p.snd.snd.snd.fst)))

/-! Separate the one initialization from all band visits. -/
def runPrice := t.reserveAt δ + bound e z (root t) (span t)
def pause (t : Phase.Trial F) (z : Solver F δ) := logFactor (far z (span t))

theorem root_pos : 0 < root t := by
  have h := root_ge t
  by_contra! q
  rw [Nat.eq_zero_of_le_zero q] at h
  simp at h

theorem enough_run :
    t.reserveAt δ ≤ runPrice t e z ∧
    bound e z (root t) (span t) ≤ runPrice t e z := by
  have a := bound_min (N:=span t) e z (root_pos t) (by have := span_enough t;omega)
  have b : 1 ≤ t.reserveAt δ := (Rounds.square_open (F:=F) e.pos).budget t
  exact ⟨le_add_of_nonneg_right (zero_le_one.trans a),le_add_of_nonneg_left
    (zero_le_one.trans b)⟩

theorem run_pos : 1 ≤ runPrice t e z :=
  ((Rounds.square_open (F:=F) e.pos).budget t).trans (enough_run t e z).1

/-! Initialize and run the deterministic outer traversal. -/
theorem pay_run :
    Paced F Phase.Trial.input (fun i => display (last i e z))
      (fun i => runPrice i e z) (fun i => pause i z) :=
  ((pay_first (F:=F) e.pos).mono (fun i => (enough_run i e z).1)).into
    ((Runner.output_program first e z).mono (fun i => (enough_run i e z).2))

end NR53.Branched.Rescan.Outer
