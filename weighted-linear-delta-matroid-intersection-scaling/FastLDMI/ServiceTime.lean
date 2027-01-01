import FastLDMI.Audit.ServiceTime.Installed
import FastLDMI.Audit.CallTree.Itemized

/-! # Each service receipt consumes at least one time unit

The service menu is a consequence of the transcript execution. For the concrete
compiler all eleven entries have positive time, so the subtask contribution
to the clock already covers the number of receipts. No input invariant or
separate asymptotic bound is needed for these lower bounds.
-/

open LDMI LDMI.Check
namespace FastLDMI
open Global CallTree Envelope Reduction Reduction.Physical
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {test : ZeroOracle z}
  {n x y : ℕ} {J : IntegerInput n x y K} {s : LDMI.Result n x y}

theorem ServiceTime.Certified.job_positive {P : Program} (cert : ServiceTime.Certified P)
    {r : P.Transcript test n x y} (u : P.executes test J s r) :
    ∀ j ∈ jobs r.events, 0 < j.ticks := by
  letI := test.equality
  intro j h
  have menu : Service (P.selected K n x y) j.op := (Program.itemized u).services j h
  exact (cert K n x y).positive menu j.effect.run

theorem CallTree.jobs_lower (l : List Piece) (w : ∀ j ∈ jobs l, 0 < j.ticks) :
    (jobs l).length ≤ jobTotal l := by
  unfold jobTotal
  generalize jobs l = q at *
  induction q with
  | nil => simp
  | cons a q ih =>
    have b := w a List.mem_cons_self
    have c := ih (fun j p => w j (List.mem_cons_of_mem _ p))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

namespace Global.Concrete
open Blocking.Tree.BandInput.Swift (Reader)
variable {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid} {a : Settings ω p v}
  {r : (compiled a).Transcript test n x y}

theorem job_positive (u : (compiled a).executes test J s r) :
    ∀ j ∈ CallTree.jobs r.events, 0 < j.ticks :=
  (ServiceTime.compiled_certified a).job_positive u

theorem jobs_le (u : (compiled a).executes test J s r) :
    (CallTree.jobs r.events).length ≤ CallTree.jobTotal r.events :=
  CallTree.jobs_lower r.events (job_positive u)

end Global.Concrete
end FastLDMI
