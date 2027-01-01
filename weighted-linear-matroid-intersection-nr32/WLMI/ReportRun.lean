import WLMI.Language.SetupRun
import WLMI.Readout
import WLMI.Ingest
import WLMI.Transfer.MoveRun

/-!
# A run from the input dimensions to the three answer arrays

The generator, the interruptible interpreter (including the tape loader),
the input copy and the final membership scans all return a value and their own cost.
Only the sum of these costs is used, for both time estimates.
-/
noncomputable section
namespace WLMI
open LV Model Twin Setup

variable {r n t d : ℕ} {K : Type u} [Field K] [DecidableEq K]

abbrev Tape (p : Compiler) (r n : ℕ) := (p.run (r,n)).1.1.Space

def run (p : Compiler) (x : Input K r n) (w : Tape p r n) : Report n × ℕ :=
  let generated := p.run (r,n)
  let source := (Ingest.load x).eval
  let body := (drive generated.1 source.1 w).eval
  let result := (Readout.emit r n body.1).eval
  (result.1,generated.2+body.2+(source.2+result.2))

def expectation (p : Compiler) (x : Input K r n) : ℝ :=
  (∑ w : Tape p r n, ((run p x w).2 : ℝ)) / (Fintype.card (Tape p r n) : ℝ)

theorem tape_size (p : Compiler) (r n : ℕ) :
    Fintype.card (Tape p r n) = 2^(p.run (r,n)).1.1.source.bits := Source.card _

def ioTime (r n : ℕ) := Ingest.time r n + Readout.time r n

theorem ioTime_le (r n : ℕ) : ioTime r n ≤ 73*max 1 n*max 1 r :=
  (Nat.add_le_add (Ingest.time_le r n) (Readout.time_le r n)).trans_eq (by ring)

/-- A cost identity for *any* program, independent of all correctness,
probability and running-time bounds. The cost of 'steps' includes sampling. -/
theorem run_cost (p : Compiler) (x : Input K r n) (w : Tape p r n) :
    (run p x w).2 = (p.run (r,n)).2 +
      (steps (p.run (r,n)).1 x w).eval.2 + ioTime r n := by
  simp only [run,Ingest.load_eval,drive_input,Readout.emit_time,ioTime]

theorem report_run {p : Compiler} {x : Input K r n} (s : Solves (p.run (r,n)).1 x t d) :
    (∀ w : Tape p r n, Optimal x (run p x w).1 ∧
      (run p x w).2 ≤ (p.run (r,n)).2 + d + ioTime r n) ∧
    expectation p x ≤ (((p.run (r,n)).2 + t + ioTime r n : ℕ) : ℝ) := by
  refine ⟨fun w => ?_,?_⟩
  · obtain ⟨y,u,e,b,c⟩ := s.1 w
    refine ⟨?_,?_⟩
    · simpa only [run,Ingest.load_eval,drive_input,e,Readout.emit_eval] using Readout.optimal b
    · rw [run_cost,e]
      exact Nat.add_le_add_right (Nat.add_le_add_left c _) _
  have hz : (Fintype.card (Tape p r n) : ℝ) ≠ 0 := by rw [tape_size]; positivity
  have he : expectation p x =
      (p.run (r,n)).2 + average (p.run (r,n)).1 x + ioTime r n := by
    unfold expectation average
    simp only [run_cost,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,add_div]
    rw [mul_comm (↑(Fintype.card (Tape p r n)) : ℝ),mul_div_cancel_right₀ _ hz,
      mul_comm (↑(Fintype.card (Tape p r n)) : ℝ),mul_div_cancel_right₀ _ hz]
  rw [he,Nat.cast_add,Nat.cast_add]
  exact add_le_add_left (add_le_add_right s.2 _) _

end WLMI
