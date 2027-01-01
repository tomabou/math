import FastLDMI.Audit.MarkedTrace.Select

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

/-- A projection of the actual trace, used only for the call census. -/
inductive Kind where
  | basis | install | watch | pivot | exchange | next
  deriving DecidableEq

def kind : {A : Type} → Routine T I K A → Kind
  | _, .basis _ => .basis
  | _, .install .. => .install
  | _, .watch .. => .watch
  | _, .pivot .. => .pivot
  | _, .exchange .. => .exchange
  | _, .next .. => .next

def label : Item T I K → Option Kind
  | .step _ => none
  | .call r => some (kind r)

def order (l : Path T I K) : List Kind := l.filterMap label

theorem order_append (p q : Path T I K) : order (p ++ q) = order p ++ order q := by
  simp [order]

theorem order_basic (l : List Steps.Event) : order (basic l : Path T I K) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

variable {c : Marked.Controller T I K} {p : Pulse A} {f : A → Pulse B}

theorem order_local (a : Replay p) :
    order (localStep c a).run.path = [] := order_basic _

theorem order_call (r : Routine T I K A) :
    order (invoke c r).run.path = [kind r] := rfl

theorem order_chain (a : Report c p) (b : ∀ x, Report c (f x)) :
    order (chain a b).run.path = order a.run.path ++ order (b p.val).run.path := by
  dsimp only [chain]
  rw [order_append,order_append,order_basic,List.append_nil,a.ok.1]

theorem order_after (a : Replay p) (b : ∀ x, Report c (f x)) :
    order (after a b).run.path = order (b p.val).run.path := by
  rw [after,order_chain,order_local,List.nil_append]

end
end FastLDMI.Audit.MarkedTrace
