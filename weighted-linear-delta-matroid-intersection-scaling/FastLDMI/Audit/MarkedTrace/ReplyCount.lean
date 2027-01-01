import FastLDMI.Audit.MarkedTrace.RunCount
import FastLDMI.Audit.MarkedTrace.Attempt

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

/-- The value L used to price the two chart operations is the actual
pivot result, not a second input matrix. -/
def replyRows (α : I → ℤ) (x : Band T I K) (t : Finset T) (d : Finset I) :=
  let L := (Marked.pivot c.axes c.kernel x.2.2 t d).val
  (Forward.selectedAxes c.axes t d).time +
    localTime c α (Marked.change c.terminals c.pairs L t d) x

theorem positive_count (α : I → ℤ) (x : Band T I K) (t : Finset T) (d : Finset I) :
    count (positive c α x t d).run.path = 14 + replyRows c α x t d := by
  simp only [positive,count_after,count_chain,pivot_count,configured_count,
    Pulse.snd,replyRows]
  omega

theorem exchange_count (α : I → ℤ) (x : Packet T I K) (t : Finset T) (d : Finset I) :
    count (exchange c α x t d).run.path = 58 + replyRows c α (Marked.openBand x).val t d := by
  have a (j : Band T I K) (b : Cargo T I K) : (Marked.attach j b).time = 15 := rfl
  have b (j : Band T I K) : (Marked.readTree j).time = 6 := rfl
  have e : (Marked.openBand x).time = 13 := rfl
  simp only [exchange,count_after,count_chain,positive_count,count_call,count_local,
    a,b,e,Pulse.snd]
  omega

theorem hit_count (α : I → ℤ) (x : Packet T I K) (t : Finset T) (d : Finset I) (g : ℕ) :
    count (respond c α x (some (t,d,g))).path =
      78 + replyRows c α (Marked.openBand x).val t d := by
  simp only [respond,handle,answer,count_append,count_basic,count_after,count_chain,
    exchange_count,count_local,Pulse.fst,Pulse.snd,Pulse.join,List.length_cons,List.length_nil]
  omega

end
end FastLDMI.Audit.MarkedTrace
