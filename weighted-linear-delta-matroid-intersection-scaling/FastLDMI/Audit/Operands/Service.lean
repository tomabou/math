import FastLDMI.Movement.Threshold
import FastLDMI.ClosedPricing.Solve

/-! # Refinements for the pulse invocations at the extended service roots

The table below is populated by the array interpreter. Each branch of
the size test receives the count from the preceding loop and invokes
only its chosen continuation. The log is a proof observation.
-/
namespace FastLDMI.Audit.Operands.Service
open LDMI Steps Movement Tier
noncomputable section
variable {A B V : Type}

/-- The count is the last result of the preceding sum, so the other
operand of the comparison is the only parameter to be loaded. -/
def checkSize (m n : ℕ) : Evaluation Bool :=
  let a : Evaluation ℕ := ⟨128,[.literal]⟩
  let b : Evaluation ℕ := ⟨m,[.load]⟩
  let c : Evaluation ℕ := ⟨a.value*b.value,a.events ++ b.events ++ [.arithmetic]⟩
  ⟨decide (c.value < n),.jump :: c.events ++ [.compare]⟩

def chooseSize (m n : ℕ) (f g : Unit → Evaluation A) :=
  (checkSize m n).cond f g

theorem choose_exact (m n : ℕ) (p q : Unit → Pulse A) (f g : Unit → Evaluation A)
    (a : Exact (f ()) (p ())) (b : Exact (g ()) (q ())) :
    Exact (chooseSize m n f g) (Movement.choose m n p q) := by
  by_cases h : 128*m < n
  · simp only [Exact,Evaluation.Emits,chooseSize,checkSize,Evaluation.cond,
      Movement.choose,Movement.threshold,decide_eq_true_eq,h,if_true,
      Pulse.invoke_val,Pulse.invoke_time,List.length_append,List.length_cons,
      List.length_nil,a.1,a.2]
    simp only [true_and]; omega
  · simp only [Exact,Evaluation.Emits,chooseSize,checkSize,Evaluation.cond,
      Movement.choose,Movement.threshold,decide_eq_true_eq,h,if_false,
      Pulse.invoke_val,Pulse.invoke_time,List.length_append,List.length_cons,
      List.length_nil,b.1,b.2]
    simp only [true_and]; omega

/-- The result of reading the key is still available when we return
the initialized groups. The ticks array is written one cell at a time. -/
def writeGroup (v : Axis V) (T : Balance.Agenda V) :
    Evaluation ((V → V) × Balance.Groups V) :=
  let r := T.last
  let k := r.key
  let t := Evaluation.array v fun _ => ⟨r,[.load]⟩
  ⟨(k,⟨k,t.value⟩),[.jump,.load,.load] ++ t.events ++ [.allocate,.store,.store]⟩

theorem group_exact (v : Axis V) (T : Balance.Agenda V) :
    Exact (writeGroup v T) (ClosedPricing.initial v T) := by
  have x := tab_exact v (fun _ => ⟨T.last,[.load]⟩) (fun _ => Pulse.ref T.last)
    (fun _ => ⟨rfl,rfl⟩)
  simp only [Exact,Evaluation.Emits,writeGroup,ClosedPricing.initial,
    ClosedPricing.groupRead, ClosedPricing.groupWrite,Pulse.invoke_val,
    Pulse.invoke_time,List.length_append,List.length_cons,List.length_nil,x.1,x.2]
  simp only [true_and]; omega

/-- For arbitrary child traces, the second takes the actual first return.
There is precisely one jump between them. -/
theorem enter_exact (p : Pulse A) (k : A → MM.Result B)
    (u : Evaluation A) (v : A → Evaluation B) (h : Exact u p)
    (t : ∀ a, (v a).Emits (k a).value (k a).cost) :
    Exact (u.compose v) (ClosedActions.enter p k) := by
  obtain ⟨a,b⟩ := Evaluation.Emits.compose (q:=v) h (t p.val)
  exact ⟨a,b.trans (Nat.add_comm _ _)⟩

end
end FastLDMI.Audit.Operands.Service
