import FastLDMI.Arms.Dag.Decision

/-! # Linear-time publication of the recovery stacks and tests

The accumulator is a list reference. Entering an Add or Lift node
prepends one constant-size mark; visiting two children shares the
input stack. A leaf retains the stack by a reference.
-/
namespace FastLDMI.Arms.Dag

structure Measured (A : Type) where
  result : A
  time : ℕ

inductive Scalar
  | read | write | jump | mul | add

def steps (s : List Scalar) := s.length

open Scalar
variable {I K : Type}

def Script.emit (tag : I × I) : Script I K → List (Mark I K) →
    List (Label I K) → Measured (List (Label I K))
  | empty,_,tail => ⟨tail,steps [.read,.jump,.read]⟩
  | say e,m,tail => ⟨(tag,⟨e,m⟩) :: tail,
      steps [.read,.jump,.read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩
  | fork p q,m,tail =>
    let r := q.emit tag m tail
    let l := p.emit tag m r.result
    ⟨l.result,steps [.read,.jump,.read,.read,.jump,.read,.jump,.read]+r.time+l.time⟩
  | add i p,m,tail =>
    let v := p.emit tag (.add i :: m) tail
    ⟨v.result,steps [.read,.jump,.read,.read,.read,.write,.write,.write,.write,.jump,.read]+v.time⟩
  | lift s x p,m,tail =>
    let v := p.emit tag (.climb s x :: m) tail
    ⟨v.result,steps [.read,.jump,.read,.read,.read,.read,.write,.write,.write,.write,.write,.jump,.read]+v.time⟩

theorem Script.emit_spec (tag : I × I) (p : Script I K)
    (m : List (Mark I K)) (tail : List (Label I K)) :
    (p.emit tag m tail).result = p.deck m tag ++ tail ∧
    (p.emit tag m tail).time ≤ 14*p.size := by
  induction p generalizing m tail with
  | empty => simp [deck,emit,steps,size]
  | say => simp [deck,emit,steps,size];omega
  | fork p q l r =>
    obtain ⟨a,b⟩ := r m tail
    obtain ⟨e,k⟩ := l m (q.emit tag m tail).result
    rw [a] at e k
    simp only [emit,e,a,deck,List.append_assoc,true_and,steps,List.length_cons,List.length_nil,size]
    omega
  | add i p ih =>
    obtain ⟨a,b⟩ := ih (.add i :: m) tail
    simp only [emit,a,deck,true_and,steps,List.length_cons,List.length_nil,size]
    omega
  | lift s x p ih =>
    obtain ⟨a,b⟩ := ih (.climb s x :: m) tail
    simp only [emit,a,deck,true_and,steps,List.length_cons,List.length_nil,size]
    omega

def issue : List (I × I) → List (Script I K) → Measured (List (Label I K))
  | r :: t,p :: s =>
    let z := issue t s
    let u := p.emit r [] z.result
    ⟨u.result,steps [.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.write,.jump,.read]+z.time+u.time⟩
  | _,_ => ⟨[],steps [.read,.jump,.read,.jump,.write]⟩

theorem issue_spec (t : List (I × I)) (s : List (Script I K)) :
    (issue t s).result = publish t s ∧ (issue t s).time ≤ 14*(nodes s+t.length+1) := by
  induction t generalizing s with
  | nil => cases s <;> simp [issue,publish,steps] <;> omega
  | cons r t ih =>
    cases s with
    | nil => simp [issue,publish,steps];omega
    | cons p s =>
      obtain ⟨a,b⟩ := ih s
      obtain ⟨g,h⟩ := p.emit_spec r [] (issue t s).result
      rw [a] at g h
      simp only [issue,publish,g,a,true_and,steps,List.length_cons,List.length_nil]
      rw [show nodes (p :: s) = p.size + nodes s from rfl]
      omega

end FastLDMI.Arms.Dag
