import FastLDMI.Global.Marked.High
import FastLDMI.Execution.Steps.Events

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

/-- The only subroutine invocations at the marked-controller boundary.
Inputs are the actual local handles read or returned earlier. No
constructor takes a procedure parameter, a precomputed answer, or a fee. -/
inductive Routine (T I K : Type) : Type → Type 1
  | basis : Global.Cache.Raw T I K → Routine T I K (Square T I K)
  | install : Store (Axes T I) K → Mat (Axes T I) K → Routine T I K (Cargo T I K)
  | watch : Store (Axes T I) K → Square T I K → Mat (Axes T I) K → Finset T →
      Marked.Pay T I → Marked.Pay T I → Routine T I K (Marked.State T I K)
  | pivot : Square T I K → Finset (Axes T I) → Routine T I K (Square T I K)
  | exchange : Store (Axes T I) K → Square T I K → Mat (Axes T I) K → Finset T →
      Marked.Pay T I → Mat (Axes T I) K → Finset T → Finset I → Marked.Pay T I →
      Routine T I K (Marked.State T I K)
  | next : Store (Axes T I) K → Finset T → Finset I → Cargo T I K →
      Routine T I K (Cargo T I K)

def perform (c : Marked.Controller T I K) : {A : Type} → Routine T I K A → Pulse A
  | _, .basis x => Global.Cache.execute c.axes c.kernel x
  | _, .install X B => c.side.install X B
  | _, .watch X G B u p q => c.positive.watch X G B u p q
  | _, .pivot X D => Forward.pivot c.axes c.kernel X D
  | _, .exchange X G B u p L t d q => c.positive.exchange X G B u p L t d q
  | _, .next X t d C => c.side.next X t d C

inductive Item (T I K : Type) : Type 1
  | step : Steps.Event → Item T I K
  | call {A : Type} : Routine T I K A → Item T I K

def ticks (c : Marked.Controller T I K) : Item T I K → ℕ
  | .step _ => 1
  | .call p => (perform c p).time

abbrev Path (T I K : Type) := List (Item T I K)

def units (c : Marked.Controller T I K) (l : Path T I K) : ℕ := (l.map (ticks c)).sum

def basic (e : List Steps.Event) : Path T I K := e.map .step

structure Run (T I K A : Type) where
  value : A
  path : Path T I K

def Exact (c : Marked.Controller T I K) (x : Run T I K A) (p : Pulse A) :=
  x.value = p.val ∧ units c x.path = p.time

end
end FastLDMI.Audit.MarkedTrace
