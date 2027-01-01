import FastLDMI.Audit.MarkedTrace.Order
import FastLDMI.Audit.MarkedTrace.Service

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

theorem initial_order (X : Store (Axes T I) K) (L : Mat (Axes T I) K) :
    order (initial c X L).run.path =
      if c.pairs.len ≤ 0 then [.install] else [] := by
  rw [initial,order_after]
  by_cases e : c.pairs.len ≤ 0
  · simp [select,Pulse.le,e,order_append,order_basic,order_call,kind]
  simp [select,Pulse.le,e,order_append,order_basic,order_local]

theorem boot_order (x : Global.Cache.Raw T I K) :
    order (boot c x).path =
      if c.pairs.len ≤ 0 then [.basis,.install] else [.basis] := by
  simp only [boot,prepare,order_after,order_chain,order_call,initial_order,
    order_local,List.append_nil,kind]
  split <;> rfl

theorem execute_order (α : I → ℤ) (f : Marked.Job T I K) (o : Marked.Instruction T I K)
    (job : ∀ X G L u k m, Report c (f X G L u k m)) (act : ∀ y, Replay (o y))
    (x : Band T I K) (j : Kind)
    (h : ∀ X G L u k m, order (job X G L u k m).run.path = [j]) :
    order (execute c α f o job act x).run.path = [j] := by
  simp only [execute,order_after,order_chain,order_local,h,List.append_nil]

theorem monitor_order (α : I → ℤ) (x : Band T I K) :
    order (monitor c α x).run.path = [.watch] := by
  unfold monitor
  apply execute_order
  intros
  rfl

theorem install_order (x : Band T I K) :
    order (installAt c x).run.path = [.install] := by
  simp only [installAt,order_after,order_chain,order_local,order_call,kind,List.append_nil]

theorem watch_order (α : I → ℤ) (x : Packet T I K) :
    order (watch c α x).path = [.watch,.install] := by
  rw [watch,observeAll,order_after,order_chain,monitor_order,install_order]
  rfl

end
end FastLDMI.Audit.MarkedTrace
