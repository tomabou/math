import FastLDMI.CounterAudit.Command
import FastLDMI.Arms.DNS.Attempt

/-! Charge the explicit countdown against the common command fee. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

variable [DecidableEq V] {d : Rules V} {e : Operations V}

def reserved : Decision V → Prop
  | .stop _ => True
  | .step _ t => 5 ≤ t

private theorem fee : 5 ≤ Search.tick := by decide

theorem back_reserved (D : Rules V) (a : State V) (x : V) (p : Pin V) (l : List V) :
    reserved (back D a x p l) := by
  cases l with
  | nil => trivial
  | cons y l =>
    rw [back]
    split
    · trivial
    simp only [reserved,contract]
    split <;> exact fee.trans (Nat.le_add_left _ _)

theorem target_reserved (D : Rules V) (a : State V) (x : V) (l : List V)
    (p : Option V) (i : V) (r : List V) :
    reserved (target D a x l p i r) := by
  unfold target
  split
  · exact fee
  split
  · exact fee
  split
  · exact back_reserved ..
  exact fee

theorem command_reserved (D : Rules V) (m : ℕ) (a : State V) :
    reserved (command D m a) := by
  unfold command
  split
  · unfold resume
    split
    · trivial
    split <;> exact fee
  split
  · trivial
  split
  · dsimp only [resolve]
    split
    · trivial
    exact fee
  exact target_reserved ..

def previous (k : ℕ) : Steps.Evaluation ℕ :=
  ⟨k-1,[.load,.compare,.branch,.literal,.arithmetic]⟩

abbrev Response (V : Type) := Measured (Tree V × Option (List V))

def run (D : Rules V) (m : ℕ) : ℕ → State V → Response V
  | 0,a => ⟨(a.root,none),Search.tick⟩
  | k+1,a =>
    match command D m a with
    | .stop u => ⟨(a.root,u),Search.tick⟩
    | .step y t =>
      let p := previous (k+1)
      let r := run D m p.value y
      ⟨r.result,t-5+p.events.length+r.time⟩

theorem run_ok (h : Match d e) (m k : ℕ) (a : Search V) :
    run d m k (state a) = observe project (Search.run e m k a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have pay := command_reserved d m (state a)
    rw [command_ok h] at pay
    rw [run,Search.run,command_ok h]
    cases b : Search.command e m a with
    | stop u => rfl
    | step y t =>
      rw [b] at pay
      have z : 5 ≤ t := pay
      simp only [decision,previous,Nat.add_sub_cancel,ih]
      rw [show ([Steps.Event.load,.compare,.branch,.literal,.arithmetic] : List Steps.Event).length =
        5 from rfl,Nat.sub_add_cancel z]
      rfl

def attempt (D : Rules V) (n : ℕ) (l : Sized V) (s : Tree V) : Response V :=
  let a := start D l.data s
  let k := (2*n+3)*l.size+1
  let z := run D l.size k a.result
  ⟨z.result,a.time+z.time+16⟩

theorem attempt_ok (h : Match d e) (n : ℕ) (l : List V) (s : Seg V) :
    attempt d n (view l) (encode s) = observe project (Search.attempt e n l s) := by
  simp only [attempt,view,start_ok h,observe,run_ok h]
  rfl

end Sizes
end
end FastLDMI.CounterAudit
