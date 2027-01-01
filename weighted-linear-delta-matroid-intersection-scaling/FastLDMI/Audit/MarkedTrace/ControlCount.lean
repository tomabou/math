import FastLDMI.Audit.MarkedTrace.Count
import FastLDMI.Audit.MarkedTrace.Service

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

theorem initial_count (X : Store (Axes T I) K) (L : Mat (Axes T I) K) :
    count (initial c X L).run.path =
      if c.pairs.len ≤ 0 then 6 else 7 := by
  rw [initial,count_after]
  by_cases e : c.pairs.len ≤ 0 <;>
    simp [select,Pulse.le,e,count_append,count_basic,count_call,count_local]

theorem boot_count (x : Global.Cache.Raw T I K) :
    count (boot c x).path = if c.pairs.len ≤ 0 then 18 else 19 := by
  simp only [boot,prepare,count_after,count_chain,count_local,count_call,initial_count,
    Pulse.fst,Pulse.snd,Pulse.join]
  split <;> rfl

theorem install_count (x : Band T I K) :
    count (installAt c x).run.path = 29 := by
  simp only [installAt,count_after,count_chain,count_call,count_local]
  rfl

def localTime (α : I → ℤ) (o : Marked.Instruction T I K) (x : Band T I K) : ℕ :=
  let u := Marked.load c.pairs α x
  let v := o u.val.1
  71 + u.time + v.time + (Marked.pay c.axes u.val.1.chart).time +
    (Marked.pay c.axes v.val.chart).time

theorem execution_count (α : I → ℤ) (f : Marked.Job T I K) (o : Marked.Instruction T I K)
    (job : ∀ X G L u k m, Report c (f X G L u k m)) (act : ∀ y, Replay (o y))
    (x : Band T I K)
    (h : ∀ X G L u k m, count (job X G L u k m).run.path = 0) :
    count (execute c α f o job act x).run.path = localTime c α o x := by
  simp only [execute,count_after,count_chain,count_local,h,Marked.write_time,
    Pulse.fst,Pulse.snd,Pulse.ref_time,Pulse.ref_val,localTime]
  omega

end
end FastLDMI.Audit.MarkedTrace
