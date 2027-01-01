import FastLDMI.Audit.DemandTrace.Ledger
import FastLDMI.Audit.DemandTrace.Prepare

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Device T I K n)

theorem plan_calls : calls (plan c).run.path = [.plan] := rfl

theorem present_calls (X : Store (Axes T I) K) (x : Cache.Dock T I K n)
    (rest : Finset T × ℕ × ℕ) :
    calls (present c X x rest).run.path = [.plan] := by
  simp only [present,execute,calls_chain,calls_after,calls_local,plan_calls,List.append_nil]

theorem prepare_calls (X : Store (Axes T I) K) (C : Cargo T I K) (rest : Finset T × ℕ × ℕ) :
    calls (prepare c (X,C,rest)).path =
      if (Cache.take n C).val.isSome then [.plan] else [] := by
  simp only [prepare,inspect,calls_after,Pulse.fst,Pulse.snd]
  cases (Cache.take n C).val <;>
    simp only [choose,calls_append,calls_basic,calls_local,calls_chain,present_calls,
      List.nil_append,List.append_nil,Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,if_false,if_true]

theorem present_time (X : Store (Axes T I) K) (x : Cache.Dock T I K n)
    (rest : Finset T × ℕ × ℕ) :
    (c.rig.present X x rest).time = c.rig.plan.time + 28 + readTime c.rig.axes := by
  have t := c.rig.run (fun q => Cache.readout q c.rig.src X x)
  have d : c.rig.device.c.v = c.rig.axes := rfl
  simp only [Cache.Rig.present,Pulse.bind_time,t.2,readout_time,d,
    Pulse.fst,Pulse.snd,Pulse.join]
  omega

theorem prepare_time (X : Store (Axes T I) K) (C : Cargo T I K) (rest : Finset T × ℕ × ℕ) :
    units c (prepare c (X,C,rest)).path =
      16 + (Cache.take n C).time +
        if (Cache.take n C).val.isSome then c.rig.plan.time + 30 + readTime c.rig.axes else 1 := by
  rw [(prepare_exact c _).2]
  simp only [Cache.Rig.prepare,Pulse.bind_time,Pulse.fst,Pulse.snd,Pulse.cases]
  cases (Cache.take n C).val <;>
    simp only [Pulse.bind_time,present_time,Pulse.ref_time,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,if_false,if_true] <;> omega

end
end FastLDMI.Audit.DemandTrace
