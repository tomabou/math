import FastLDMI.Audit.DemandTrace.Solve
import FastLDMI.Audit.DemandTrace.Ledger

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

abbrev View (T I K : Type) := Platter.View (Axes T I) K

def args (v : View T I K) (live : Finset T) (g : ℕ) : Arg T I K :=
  (v.2.1,v.2.2.1,v.2.2.2,live,g)

variable (c : Device T I K n)

theorem query_calls (v : View T I K) (live : Finset T) (g : ℕ) :
    calls (query c v live g).run.path = [.routine v.2.1 v.1 (args v live g)] := by
  simp only [query,calls_after]
  rfl

theorem query_time (v : View T I K) (live : Finset T) (g : ℕ) :
    (Platter.Concrete.query c.terms c.pairs c.settings.axis c.valid c.width v live g).time =
      38 + (dispatch c v.2.1 v.1 (args v live g)).time := by
  change (dispatchQuery c v live g).time = _
  unfold dispatchQuery
  simp only [Pulse.bind_time,Pulse.fst,Pulse.snd,Pulse.join]
  unfold args
  omega

theorem report_time (j : Batch.Result T I) : (Platter.report j).time = 13 := by
  simp only [Platter.report,Pulse.bind_time,Pulse.snd,Pulse.lt,Pulse.test_time,
    Pulse.ref_time,ite_self]

def select (v : View T I K) (live : Finset T) (g : ℕ) :=
  dispatch c v.2.1 v.1 (args v live g)

theorem select_value (v : View T I K) (live : Finset T) (g : ℕ) :
    (Platter.Concrete.query c.terms c.pairs c.settings.axis c.valid c.width v live g).val =
      (select c v live g).val := rfl

theorem selected {v : View T I K} {live : Finset T} {g : ℕ} {r : Batch.Result T I} {k : ℕ}
    (h : request c v.2.1 v.1 (args v live g) r k) :
    (select c v live g).val = r ∧ (select c v live g).time = 1 + k :=
  Pulse.call_run (p:=request c v.2.1 v.1) (x:=args v live g)
    (Platter.Concrete.routine_det (K:=K) c.terms c.pairs c.settings.axis c.valid
      c.width v.2.1 v.1) (∅,∅,0) h

end
end FastLDMI.Audit.DemandTrace
