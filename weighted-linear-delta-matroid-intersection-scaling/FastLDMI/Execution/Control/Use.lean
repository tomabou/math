import FastLDMI.Execution.Number.Interpreter

/-! Observations attach natural operands and results to primitive events. Handles and tags remain atomic. None of this data is fed back to execution. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

abbrev Sheet := List (Event × List ℕ)

def erase (l : Sheet) := l.map Prod.fst

def Within (b : ℕ) (l : Sheet) := ∀ z ∈ l, ∀ x ∈ z.2, x ≤ b

theorem within_join {l r : Sheet} :
    Within b (l ++ r) ↔ Within b l ∧ Within b r := by
  simp only [Within,List.mem_append,or_imp,forall_and]

theorem erase_join (l r : Sheet) :
    erase (l ++ r) = erase l ++ erase r := List.map_append

def mark (l : List Event) (d : List ℕ := []) : Sheet :=
  l.map (fun e => (e,d))

theorem erase_mark (l : List Event) (d : List ℕ) : erase (mark l d) = l := by
  simp [erase,mark,Function.comp_def]

theorem within_mark {d : List ℕ} (l : List Event) (h : ∀ x ∈ d, x ≤ b) :
    Within b (mark l d) := by
  intro z hz
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
  exact h

theorem bare (b : ℕ) (l : List Event) : Within b (mark l) :=
  within_mark l (by simp)

def equalArgs [DecidableEq A] (k : Scalar A) : A × A → List ℕ :=
  match k with
  | .index => fun x => [x.1.val,x.2.val]
  | .nat => fun x => [x.1,x.2]
  | .bool => fun _ => []
  | .rule => fun _ => []

def arguments {f : A → B} (p : Atom f) : A → List ℕ :=
  match p with
  | .read => fun x => [x.2.val]
  | .test => fun x => [x.2.val]
  | @Atom.eq _ _ k => equalArgs k
  | .low k _ => fun _ => [k]
  | .plus => fun x => [x.1,x.2,x.1+x.2]
  | .minus => fun x => [x.1,x.2,x.1-x.2]
  | .times => fun x => [x.1,x.2,x.1*x.2]
  | .le => fun x => [x.1,x.2]
  | .lt => fun x => [x.1,x.2]
  | .integer => fun x => [x]
  | _ => fun _ => []

end FastLDMI.Steps.Arithmetic
