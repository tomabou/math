import FastLDMI.TrailPass.Frame
import FastLDMI.TrailPass.Probe

/-! Local events use one tick. A comparison contributes its own operations, interpreted with the actual ordered axis. -/

namespace FastLDMI.TrailPass
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}
variable [DecidableEq K]

abbrev Token (I K : Type) := Steps.Event ⊕ Arms.Dag.Op I K
abbrev Log (I K : Type) := List (Token I K)

def record (l : List Steps.Event) : Log I K := l.map Sum.inl
def invoke (r : Parts I K) : Log I K := (r.flatMap Arms.Dag.Part.ops).map Sum.inr

variable [Fintype I]

def tick (o : Order I) : Token I K → ℕ
  | .inl _ => 1
  | .inr op => op.cost o

def time (o : Order I) (l : Log I K) : ℕ := (l.map (tick o)).sum

theorem time_append (o : Order I) (l r : Log I K) :
    time o (l ++ r) = time o l + time o r := by
  simp only [time,List.map_append,List.sum_append]

theorem time_record (o : Order I) (l : List Steps.Event) :
    time (K:=K) o (record l) = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change 1 + time (K:=K) o (record xs) = _
    rw [ih,Nat.add_comm]
    rfl

theorem time_invoke (o : Order I) (l : Parts I K) :
    time o (invoke l) = charge o l := by
  simp only [time,invoke,List.map_map]
  rfl

end
end FastLDMI.TrailPass

/-! Log generation follows the two lists in lockstep. Only the new mask and coloring from the probe enter the local worker. It uses the supplied script. -/

namespace FastLDMI.TrailPass
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}
variable [DecidableEq K]
variable [Fintype I] {h : ZeroOracle z} {o : Order I} {C : Dag.Board I K}
    {A L U J : Finset I} {φ ψ : I → I} {T : List (I × I)}
    {S : List (Script I K)} {i j : I} {P Q : Script I K}
    {x : Reply I K} {l : Log I K} {n : ℕ} {r : Parts I K}

inductive Runs (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A : Finset I) :
    Finset I → (I → I) → Finset I → List (I × I) → List (Script I K) →
    Reply I K → Log I K → Prop
  | stop {L φ U} :
      Runs h o C A L φ U [] [] (TrailPass.stop h o A L φ U).value
        (record (TrailPass.stop h o A L φ U).events)
  | more {L φ U i j T P S J ψ Q r x l} :
      ProbeLog o (symbols C) A L (enter φ i j T P S).value.paint
        (enter φ i j T P S).value.i (enter φ i j T P S).value.j J ψ Q r →
      Runs h o C A J ψ
        (descend h o C A U (enter φ i j T P S).value J ψ).value.free
        (descend h o C A U (enter φ i j T P S).value J ψ).value.pairs
        (descend h o C A U (enter φ i j T P S).value J ψ).value.scripts x l →
      Runs h o C A L φ U ((i,j)::T) (P::S)
        (resume h o (descend h o C A U (enter φ i j T P S).value J ψ).value x).value
        (record (enter φ i j T P S).events ++ invoke r ++
          record (descend h o C A U (enter φ i j T P S).value J ψ).events ++ l ++
          record (resume h o (descend h o C A U (enter φ i j T P S).value J ψ).value x).events)

theorem step_time (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A L U : Finset I)
    (φ : I → I) (i j : I) (T : List (I × I)) (P : Script I K) (S : List (Script I K))
    (J : Finset I) (ψ : I → I) (r : Parts I K) (x : Reply I K) (l : Log I K) :
    let a := enter φ i j T P S
    let b := descend h o C A U a.value J ψ
    let c := resume h o b.value x
    let v := Pay.hand o C A L φ J ψ U (i,j) P
    time o (record a.events ++ invoke r ++ record b.events ++ l ++ record c.events) =
      charge o r + v.time + time o l + (Pay.combined o ψ v.result x).time + Pay.overhead := by
  dsimp only
  simp only [time_append,time_record,time_invoke,(enter_exact ..).1,(enter_exact ..).2,
    (resume_exact ..).2,(descend_exact h o C A L ..).2,(descend_exact h o C A L ..).1]
  change _ = _ + 30
  omega

end
end FastLDMI.TrailPass
