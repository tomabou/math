import FastLDMI.Audit.CallTree.Fragment

/-! # Reading all reduction and digit instructions in execution order -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

abbrev OuterOp := LDMI.Event ⊕ Scaling.DigitSteps.Op

def outside : Piece → List OuterOp
  | .reduction e => [.inl e]
  | .digit o => [.inr o]
  | _ => []

def outline (l : List Piece) := l.flatMap outside

theorem outline_append (l r : List Piece) : outline (l ++ r) = outline l ++ outline r :=
  List.flatMap_append

theorem outline_steps (l : List Steps.Event) : outline (l.map Piece.step) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih => exact ih

theorem Plan.internal {A} {r : Action A} (m : Plan r) {y l} (t : m.performs y l) :
    outline l = [] := by
  induction m generalizing l with
  | «calc» q =>
    rw [performs] at t
    obtain ⟨_,rfl⟩ := t
    rfl
  | invoke op q =>
    rw [performs] at t
    obtain ⟨_,_,rfl⟩ := t
    rfl
  | number p q =>
    rw [performs] at t
    obtain ⟨_,rfl⟩ := t
    rw [outline_append,outline_steps]
    rfl
  | chain p q ih jh =>
    rw [performs] at t
    obtain ⟨x,i,j,a,b,rfl⟩ := t
    rw [outline_append,outline_append,ih a,jh x b]
    rfl
  | branch v p q ih jh =>
    rw [performs] at t
    obtain ⟨i,a,rfl⟩ := t
    rw [outline_append]
    cases v
    · exact jh a
    · exact ih a
  | decode o p ih =>
    rw [performs] at t
    obtain ⟨x,i,_,a,rfl⟩ := t
    rw [outline_append,ih x a]
    rfl

def Fragment.outlineOf : Fragment → List OuterOp
  | .unit e => outside e
  | .effect .. => []

theorem Fragment.outline_eq {f : Fragment} {i} (e : f.proceeds i) :
    outline i = f.outlineOf := by
  cases f with
  | unit u =>
    rw [proceeds] at e
    subst i
    exact List.append_nil _
  | effect p => exact p.internal e

theorem Sequence.outline_eq {l i} (e : Sequence l i) :
    outline i = l.flatMap Fragment.outlineOf := by
  induction e with
  | nil => rfl
  | cons a _ ih => rw [outline_append,Fragment.outline_eq a,ih,List.flatMap_cons]

end
end FastLDMI.CallTree

