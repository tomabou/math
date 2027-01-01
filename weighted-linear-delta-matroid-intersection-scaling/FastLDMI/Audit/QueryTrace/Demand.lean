import FastLDMI.Audit.QueryTrace.Split
import FastLDMI.Audit.DemandTrace.Entry

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

open DemandTrace

variable {n : ℕ} (c : Device T I K n)
    (X : Store (Axes T I) K) (A : Square T I K)
    (z : Axes T I → Spoke.Cell (Axes T I) K) (live : Finset T) (g lim : ℕ)

/-- The expanded version of the successful demand receipt. Its time
inside the call is the observed ordinary-search time plus the two
pieces of scalar execution and all the selected support operations. -/
def Receipt (r : Marked.Answer T I) (t : ℕ) : Prop :=
  let v := viewAt c X A z g
  let a := args v.val live g
  let ord := c.catalog.task (K:=K) c.terms c.settings.axis c.width v.val.2.1 v.val.1
  ∃ y k, Performs c.terms c.pairs c.settings.axis ord a y k ∧
    r = (Platter.report y).val ∧
    t = 81 + (Pulse.tab c.settings.axis Platter.opposite).time + v.time + (1+k)

theorem receipt_iff (r : Marked.Answer T I) (t : ℕ) :
    Receipt c X A z live g r t ↔ Found c X A z live g r t := by
  simp only [Receipt,Found,DemandTrace.request,routine_iff]

theorem run_iff (h : Paid c (viewAt c X A z g).val live g)
    (r : Marked.Answer T I) (t : ℕ) :
    ((solve c (X,A,z,live,g,lim)).value = r ∧
      DemandTrace.units c (solve c (X,A,z,live,g,lim)).path = t) ↔
    Receipt c X A z live g r t :=
  (solve_iff c X A z live g lim h r t).trans (receipt_iff ..).symm

end
end FastLDMI.Audit.QueryTrace
