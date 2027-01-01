import FastLDMI.Audit.MarkedTrace.Routine
import FastLDMI.Audit.Harvest.Core

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable {c : Marked.Controller T I K}

theorem units_append (c : Marked.Controller T I K) (p q : Path T I K) :
    units c (p ++ q) = units c p + units c q := by simp [units]

theorem units_basic (c : Marked.Controller T I K) (l : List Steps.Event) :
    units c (basic l) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 1 + units c (basic l) = _
    rw [ih,List.length_cons,Nat.add_comm]

structure Report (c : Marked.Controller T I K) {A : Type} (p : Pulse A) where
  run : Run T I K A
  ok : Exact c run p

def localStep (c : Marked.Controller T I K) {p : Pulse A} (a : Replay p) : Report c p :=
  ⟨⟨a.act.value,basic a.act.events⟩,a.ok.1,(units_basic c _).trans a.ok.2⟩

def invoke (c : Marked.Controller T I K) (r : Routine T I K A) : Report c (perform c r) :=
  ⟨⟨(perform c r).val,[.call r]⟩,rfl,Nat.add_zero _⟩

/-- In particular the user of a subroutine sees the actual value
it returned. The following one-slot store retains that result. -/
def chain {p : Pulse A} {f : A → Pulse B}
    (a : Report c p) (b : ∀ x, Report c (f x)) : Report c (p >>= f) :=
  let z := b a.run.value
  ⟨⟨z.run.value,a.run.path ++ basic [.store] ++ z.run.path⟩,
    z.ok.1.trans (congrArg (fun x => (f x).val) a.ok.1),by
      have t := z.ok.2.trans (congrArg (fun x => (f x).time) a.ok.1)
      simp only [units_append,units_basic,a.ok.2,t,List.length_cons,List.length_nil,
        Pulse.bind_time]⟩

def after {p : Pulse A} {f : A → Pulse B}
    (a : Replay p) (b : ∀ x, Report c (f x)) : Report c (p >>= f) :=
  chain (localStep c a) b

end
end FastLDMI.Audit.MarkedTrace
