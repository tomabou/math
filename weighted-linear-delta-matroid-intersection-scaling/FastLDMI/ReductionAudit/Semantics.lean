import LDMI.Run
import LDMI.Control
import Mathlib.Algebra.Order.Ring.Rat

/-! # A signed scalar check at each arithmetic event of the reduction -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

/-- A weight is represented by an integer of the stated magnitude. -/
def Fits (L : ℕ) (q : ℚ) := ∃ b : ℤ, q = (b : ℚ) ∧ b.natAbs ≤ L

/-- The check uses the arguments and actual result of the step.
Halving is excluded here, even for even data. -/
def permitted {f : A → B} (L : ℕ) (a : Atom o f) (x : A) : Prop :=
  match a with
  | .wzero => Fits L o.nil
  | .plus => Fits L x.1 ∧ Fits L x.2 ∧ Fits L (o.plus x.1 x.2)
  | .minus => Fits L x.1 ∧ Fits L x.2 ∧ Fits L (o.minus x.1 x.2)
  | .le => Fits L x.1 ∧ Fits L x.2
  | .half => False
  | _ => True

/-- Matoya's big-step evaluation, with one extra conjunct at atomic
events. Moves, branching, scans, array writes and unobserved peak storage
are unchanged. The checking predicates are logical side conditions. -/
def Annotated {A B : Type} {f : A → B} (L : ℕ) (p : Code o f)
    (x : A) (r : Execution B) : Prop :=
  match p with
  | .atom a => a.Fires x r ∧ permitted L a x
  | .reciprocal => r = guarded o x
  | .pair u v => ∃ a b, Annotated L u x a ∧ Annotated L v x b ∧ r = .pair a b
  | .seq u v => ∃ a b, Annotated L u x a ∧ Annotated L v a.value b ∧ r = .seq a b
  | .cond c u v => ∃ a b, Annotated L c x a ∧
      (if a.value then Annotated L u x b else Annotated L v x b) ∧ r = .branch a b
  | .casesOpt c u v => ∃ a b, Annotated L c x a ∧
      a.value.elim (Annotated L u x b) (fun i => Annotated L v (x,i) b) ∧ r = .casesTag a b
  | .casesSum c u v => ∃ a b, Annotated L c x a ∧
      a.value.elim (fun i => Annotated L u (x,i) b) (fun j => Annotated L v (x,j) b) ∧
        r = .casesTag a b
  | .tab _ k u => ∃ slots t,
      Writes (fun i a => Annotated L u (x,i) a) slots k.indices t ∧ r = .tab k slots t
  | .scan _ k s u v => ∃ a b, Annotated L u x a ∧
      Visits (fun z i t => Annotated L v (x,z,i) t) k.indices a.value b ∧ r = .scan k s a b

/-- The annotation must cover every execution, with the *same* returned
value, event trace and peak. -/
def Safe {f : A → B} (L : ℕ) (p : Code o f) (x : A) :=
  ∀ ⦃r⦄, p.Exec x r → Annotated L p x r

theorem value {f : A → B} {p : Code o f} {x : A} {r : Execution B} (e : p.Exec x r) :
    r.value = f x := by
  rw [(p.exec_iff _ _).mp e]
  exact (p.finish x).correct

end FastLDMI.ReductionAudit
