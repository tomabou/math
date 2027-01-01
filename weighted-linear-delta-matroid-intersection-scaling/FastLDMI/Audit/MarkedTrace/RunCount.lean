import FastLDMI.Audit.MarkedTrace.ControlCount

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

theorem monitor_count (α : I → ℤ) (x : Band T I K) :
    count (monitor c α x).run.path = localTime c α (Marked.watch c.pairs) x := by
  unfold monitor
  apply execution_count
  intros
  rfl

theorem watch_count (α : I → ℤ) (x : Packet T I K) :
    count (watch c α x).path =
      44 + localTime c α (Marked.watch c.pairs) (Marked.openBand x).val := by
  simp only [watch,observeAll,count_after,count_chain,monitor_count,install_count]
  have h : (Marked.openBand x).time = 13 := rfl
  omega

theorem pivot_count (L : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    count (pivot c L t d).run.path = (Forward.selectedAxes c.axes t d).time + 3 := by
  simp only [pivot,count_after,count_call,Pulse.ref_time]

theorem configured_count (α : I → ℤ) (x : Band T I K) (L : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    count (configured c α x L t d).run.path =
      4 + localTime c α (Marked.change c.terminals c.pairs L t d) x := by
  dsimp only [configured]
  rw [count_append,count_basic]
  apply congrArg (Nat.add 4)
  unfold exchangeAt
  apply execution_count
  intros
  rfl

end
end FastLDMI.Audit.MarkedTrace
