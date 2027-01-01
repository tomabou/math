import FastLDMI.Audit.MarkedTrace.OrderControl
import FastLDMI.Audit.MarkedTrace.Attempt

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

theorem pivot_order (L : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    order (pivot c L t d).run.path = [.pivot] := by
  simp only [pivot,order_after,order_call,kind]

theorem configured_order (α : I → ℤ) (x : Band T I K) (L : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    order (configured c α x L t d).run.path = [.exchange] := by
  dsimp only [configured]
  rw [order_append,order_basic,List.nil_append]
  unfold exchangeAt
  apply execute_order
  intros
  rfl

theorem positive_order (α : I → ℤ) (x : Band T I K) (t : Finset T) (d : Finset I) :
    order (positive c α x t d).run.path = [.pivot,.exchange] := by
  simp only [positive,order_after,order_chain,pivot_order,configured_order,
    List.cons_append,List.nil_append]

theorem exchange_order (α : I → ℤ) (x : Packet T I K) (t : Finset T) (d : Finset I) :
    order (exchange c α x t d).run.path = [.pivot,.exchange,.next] := by
  simp only [exchange,order_after,order_chain,positive_order,order_call,order_local,kind,
    List.cons_append,List.nil_append]

theorem respond_order (α : I → ℤ) (x : Packet T I K) (p : Marked.Answer T I) :
    order (respond c α x p).path =
      if p.isSome then [.pivot,.exchange,.next] else [] := by
  cases p with
  | none => rw [(miss c α x).2,order_basic]; rfl
  | some a =>
    simp only [respond,handle,answer,order_append,order_basic,order_after,order_chain,
      exchange_order,order_local,List.nil_append,List.append_nil,Option.isSome_some,if_true]

end
end FastLDMI.Audit.MarkedTrace
