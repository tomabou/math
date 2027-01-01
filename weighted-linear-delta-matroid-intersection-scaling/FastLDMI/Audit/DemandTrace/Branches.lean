import FastLDMI.Audit.DemandTrace.Observe

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Device T I K n) (X : Store (Axes T I) K) (rest : Finset T × ℕ × ℕ)

theorem off (C : Cargo T I K) (bad : (Cache.take n C).val = none) :
    (prepare c (X,C,rest)).value = none ∧ calls (prepare c (X,C,rest)).path = [] ∧
      count (prepare c (X,C,rest)).path = 17 + (Cache.take n C).time := by
  have a := (prepare_exact c (X,C,rest)).1
  have b := prepare_calls c X C rest
  have v := prepare_time c X C rest
  rw [split,b] at v
  simp only [Cache.Rig.prepare,Pulse.bind_val,Pulse.fst,Pulse.snd,bad,
    Pulse.cases,Pulse.ref_val] at a
  rw [bad] at b v
  refine ⟨a,b,?_⟩
  change _ + 0 = 16 + _ + 1 at v
  omega

theorem absent :
    (prepare c (X,none,rest)).value = none ∧
    calls (prepare c (X,none,rest)).path = [] ∧
    count (prepare c (X,none,rest)).path = 21 :=
  off c X rest none rfl

theorem mismatch {m : ℕ} (x : Cache.Dock T I K m) (h : m ≠ n) :
    (prepare c (X,Cache.stored x,rest)).value = none ∧
    calls (prepare c (X,Cache.stored x,rest)).path = [] ∧
    count (prepare c (X,Cache.stored x,rest)).path = 35 := by
  have p := (take n (Cache.stored x)).ok
  have e := take_miss x h
  have k := off c X rest (Cache.stored x) (p.1.symm.trans e.1)
  rw [p.2.symm.trans e.2] at k
  exact k

theorem ready (x : Cache.Dock T I K n) :
    let z := Cache.readout c.rig.device c.rig.src X x
    (prepare c (X,Cache.stored x,rest)).value = some (X,z.val.1,z.val.2,rest) ∧
    calls (prepare c (X,Cache.stored x,rest)).path = [.plan] ∧
    count (prepare c (X,Cache.stored x,rest)).path =
      66 + readTime c.rig.axes := by
  have a := (prepare_exact c (X,Cache.stored x,rest)).1
  have b := prepare_calls c X (Cache.stored x) rest
  have v := prepare_time c X (Cache.stored x) rest
  have t := (take n (Cache.stored x)).ok.2.symm.trans (take_hit x).2
  rw [split,b] at v
  rw [(Cache.take_ok x).1] at b v
  refine ⟨a.trans (c.rig.prepare_ok X x rest).1,b,?_⟩
  change _ + (c.rig.plan.time + 0) = 16 + _ + (c.rig.plan.time + 30 + _) at v
  omega

end
end FastLDMI.Audit.DemandTrace
