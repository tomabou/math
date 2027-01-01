import FastLDMI.Audit.CallTree.Prepare
import FastLDMI.Execution.Number.Correct
import FastLDMI.Global.Reset
import FastLDMI.Audit.Whole.Tape

/-! # Replaying the administrative syntax of physical actions -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


/-- A physical call record is typed by the actual argument. It carries
an execution of the indicated task, including its input and output. -/
inductive Piece where
  | reduction (e : LDMI.Event)
  | digit (o : Scaling.DigitSteps.Op)
  | step (e : Steps.Event)
  | calc {T : Type} (p : Pulse T)
  | task {U T : Type} (op : Scaling.Task U T) (x : U) (e : Paid op x)

def Piece.ticks : Piece → ℕ
  | .reduction _ | .digit _ | .step _ => 1
  | .calc p => p.time
  | .task _ _ e => e.ticks

def duration (w : List Piece) := (w.map Piece.ticks).sum

theorem duration_append (a b : List Piece) : duration (a ++ b) = duration a + duration b := by
  simp [duration]

theorem duration_steps (e : List Steps.Event) : duration (e.map Piece.step) = e.length := by
  induction e with
  | nil => rfl
  | cons v e ih =>
    change 1 + duration (e.map Piece.step) = _
    rw [ih,List.length_cons,Nat.add_comm]

/-- Syntax indexed by the actual action. There is no constructor that
runs a whole action as an atomic black box. -/
inductive Plan : {T : Type} → Action T → Type 1 where
  | calc {T} (q : Pulse T) : Plan (Action.calcOn q)
  | invoke {T U} (op : Scaling.Task T U) (q : Pulse T) : Plan (Action.invoke op q)
  | number {T U} {f : T → U} (p : Prog f) (q : Pulse T) : Plan (runNum p q)
  | chain {T U} {a : Action T} {b : T → Action U} (p : Plan a) (q : ∀ x, Plan (b x)) :
      Plan (Action.chain a b)
  | branch {T} (v : Bool) {a b : Action T} (p : Plan a) (q : Plan b) :
      Plan (Action.branch v a b)
  | decode {T U} (o : Option T) {a : T → Action U} (p : ∀ x, Plan (a x)) :
      Plan (Action.decode o a)

namespace Plan

/-- Operations are concatenated in execution order. Numerical code is
executed through its interpreter. Empty options have no returning path. -/
def performs {A : Type} {r : Action A} (m : Plan r) : A → List Piece → Prop :=
  match m with
  | .calc q => fun y l => y = q.val ∧ l = [.calc q]
  | .invoke op q => fun y l => ∃ e : Paid op q.val, y = e.result ∧
      l = [.calc q,.step .jump,.task op q.val e,.step .jump]
  | .number p q => fun y l =>
      let a := Steps.runProg p q.val
      y = a.value ∧ l = [.calc q,.step .jump] ++ a.events.map Piece.step
  | .chain p q => fun y l => ∃ x i j, p.performs x i ∧ (q x).performs y j ∧
      l = i ++ [.step .store] ++ j
  | .branch v p q => fun y l =>
      ∃ i, (if v then p.performs else q.performs) y i ∧ l = [.step .load,.step .branch] ++ i
  | .decode o p => fun y l =>
      ∃ x i, o = some x ∧ (p x).performs y i ∧ l = [.step .tag,.step .branch,.step .load] ++ i

def Stable {A : Type} {r : Action A} (m : Plan r) : Prop :=
  match m with
  | .calc _ | .number _ _ => True
  | .invoke op _ => op.Deterministic
  | .chain p q => p.Stable ∧ ∀ x, (q x).Stable
  | .branch _ p q => p.Stable ∧ q.Stable
  | .decode _ p => ∀ x, (p x).Stable

end Plan

end
end FastLDMI.CallTree
