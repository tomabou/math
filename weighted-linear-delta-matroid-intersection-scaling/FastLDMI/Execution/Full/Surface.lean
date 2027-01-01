import FastLDMI.Execution.Surface.Forest
import FastLDMI.Execution.Surface.Limits
import FastLDMI.Execution.Full.Record

/-! # Exact correspondence of the top-level instructions on both tapes -/

open LDMI
namespace FastLDMI.Operational
open Global CallTree Envelope Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 220000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {r : P.Transcript test n x y}

theorem reload_summary {a b : Backend n x y K} (h : a = b) (t : Whole.Tape (calls a)) :
    (reload h t).flatMap summary = t.flatMap summary := by
  subst b
  rfl

theorem unpack_summary (l : Record P test n x y) :
    (unpack l).flatMap summary = l.tape.flatMap summary := by
  letI := test.equality
  unfold unpack
  exact reload_summary (installed_eq P K n x y) l.tape

/-- Reading off every signed operation and every reduction step from
the expanded physical stream gives exactly the ordered controller
word, with four projections and stores at each digit return. -/
theorem surface (u : P.executes test J s r) :
    outline r.operations = (erase r).tape.flatMap summary := by
  letI := test.equality
  have h := CallTree.Handler.summary_eq (P.installs K n x y) r.calls u.2
  have k : outline r.operations = outline r.events := by
    rw [Program.Transcript.operations,stream,outline_append,outline_steps,List.nil_append]
  have b := unpack_summary (erase r)
  rw [erase_tape r] at b
  exact (k.trans h).trans b

end
end FastLDMI.Operational
