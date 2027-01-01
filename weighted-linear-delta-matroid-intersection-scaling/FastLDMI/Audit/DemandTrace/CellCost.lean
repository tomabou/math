import FastLDMI.Audit.DemandTrace.Cells

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {V W A K : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Field K] [DecidableEq K]

theorem newborn_time (K : Type) (v : Axis V) (q : V → ℤ) (h : V) :
    (Spoke.newborn K v q h).time = 14 + v.len*11 := by
  have a := tab_time v (p:=fun i => do
      let b ← Pulse.equal v i h
      Pulse.test b (fun _ => Pulse.ref 0) (fun _ => Pulse.ref 1))
    (k:=7) (by intro i; simp only [Pulse.bind_time,Pulse.equal,
      Pulse.test_time,Pulse.ref_time,ite_self])
  simp only [Spoke.newborn,Pulse.bind_time,a,Spoke.mkCell,Pulse.ref_time]
  omega

theorem head_time (R : Slate.Register V W K) (f : Spoke.Cell V K) (z : V → ℕ) (i : V) :
    (Slate.atHead R f z i).time = 16 := by
  simp only [Slate.atHead,Pulse.bind_time,Pulse.read,Slate.find_time,
    Slate.find_val,Pulse.cases]
  cases R i (z i) <;> rfl

theorem load_time (v : Axis V) (q : V → ℤ) (h : V) (z : V → ℕ)
    (R : Slate.Register V W K) :
    (Slate.load v q h z R).time = 19 + v.len*31 := by
  have a := tab_time v (head_time R (Spoke.newborn K v q h).val z)
  simp only [Slate.load,Pulse.bind_time,a,newborn_time]
  omega

end
end FastLDMI.Audit.DemandTrace
