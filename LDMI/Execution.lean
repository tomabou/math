import LDMI.Events

/-! Big-step evaluation of a closed program. A table judgement requires
a write of the result of the actual body call at each index. A scan feeds
the result of each call into the next. No transition may supply its own cost. -/
namespace LDMI
variable {K W A B I : Type} {o : Ops K W}

/-- A report for every visited slot, in order. The table as a whole is
specified by the contents of the slots, with no equality test on arrays. -/
def Writes (step : I → Execution B → Prop) (slots : I → B) : List I → Execution Unit → Prop
  | [], r => r = .stop ()
  | i :: is, r => ∃ a t, step i a ∧ slots i = a.value ∧ Writes step slots is t ∧ r = .write a t

def Visits (step : B → I → Execution B → Prop) : List I → B → Execution B → Prop
  | [], b, r => r = .stop b
  | i :: is, b, r => ∃ a t, step b i a ∧ Visits step is a.value t ∧ r = .next a t

namespace Code

/-- Finite execution. The result includes the ordered unit operations
and the simultaneous storage reserved in this execution. -/
def Exec {A B : Type} {f : A → B} (p : Code o f) (x : A) (r : Execution B) : Prop :=
  match p with
  | .atom a => a.Fires x r
  | .reciprocal => r = guarded o x
  | .pair u v => ∃ a b, u.Exec x a ∧ v.Exec x b ∧ r = .pair a b
  | .seq u v => ∃ a b, u.Exec x a ∧ v.Exec a.value b ∧ r = .seq a b
  | .cond c u v => ∃ a b, c.Exec x a ∧
      (if a.value then u.Exec x b else v.Exec x b) ∧ r = .branch a b
  | .casesOpt c u v => ∃ a b, c.Exec x a ∧
      a.value.elim (u.Exec x b) (fun i => v.Exec (x,i) b) ∧ r = .casesTag a b
  | .casesSum c u v => ∃ a b, c.Exec x a ∧
      a.value.elim (fun i => u.Exec (x,i) b) (fun j => v.Exec (x,j) b) ∧ r = .casesTag a b
  | .tab _ k u => ∃ slots t,
      Writes (fun i a => u.Exec (x,i) a) slots k.indices t ∧ r = .tab k slots t
  | .scan _ k s u v => ∃ a b, u.Exec x a ∧
      Visits (fun z i t => v.Exec (x,z,i) t) k.indices a.value b ∧ r = .scan k s a b

end Code

/-- Constructive certificate for a relation. The report and its proof
are produced together. Only the report survives proof erasure. -/
structure Finished (R : Execution B → Prop) (val : B) (T M : ℕ) where
  out : Execution B
  exact_run : ∀ r, R r ↔ r = out
  correct : out.value = val
  time : out.trace.length ≤ T
  space : out.peak ≤ M

end LDMI
