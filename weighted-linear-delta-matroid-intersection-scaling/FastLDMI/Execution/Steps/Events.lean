import FastLDMI.Micro.Run

/-!
# A second operational interpretation of the two finite array languages

An event is one primitive operation. The list is a mathematical observation
of the execution. It is never supplied to a branch or to a later instruction.
Each combinator below uses the actual return value of its predecessor.
-/

namespace FastLDMI.Steps

inductive Event where
  | load | store | literal | tag | compare | arithmetic | field | zero
  | index | jump | branch | allocate | fetch | divide
  deriving DecidableEq

structure Evaluation (A : Type) where
  value : A
  events : List Event

namespace Evaluation
variable {A B C D : Type} {x : A} {y : B} {z : C} {n m r : ℕ}

def Emits (p : Evaluation B) (y : B) (n : ℕ) : Prop :=
  p.value = y ∧ p.events.length = n

def paired (p : Evaluation B) (q : Evaluation C) : Evaluation (B × C) :=
  ⟨(p.value,q.value),p.events ++ q.events ++ [.store,.store]⟩

def compose (p : Evaluation B) (q : B → Evaluation C) : Evaluation C :=
  let a := q p.value
  ⟨a.value,p.events ++ [.jump] ++ a.events⟩

def keep (x : A) (p : Evaluation B) (q : A × B → Evaluation C) : Evaluation C :=
  let a := q (x,p.value)
  ⟨a.value,p.events ++ [.store,.store,.jump] ++ a.events⟩

def cond (p : Evaluation Bool) (q v : Unit → Evaluation B) : Evaluation B :=
  let z := if p.value then q () else v ()
  ⟨z.value,p.events ++ [.branch] ++ z.events⟩

def option (p : Evaluation (Option C)) (q : Unit → Evaluation B) (v : C → Evaluation B) :
    Evaluation B :=
  let z := match p.value with
    | none => q ()
    | some u => v u
  ⟨z.value,p.events ++ [.tag,.branch,.load] ++ z.events⟩

def either (p : Evaluation (C ⊕ D)) (q : C → Evaluation B) (v : D → Evaluation B) :
    Evaluation B :=
  let z := Sum.elim q v p.value
  ⟨z.value,p.events ++ [.tag,.branch,.load] ++ z.events⟩

theorem Emits.paired {p : Evaluation B} {q : Evaluation C} (a : p.Emits y n)
    (b : q.Emits z m) : (p.paired q).Emits (y,z) (n+m+2) := by
  simp [Emits,Evaluation.paired,a.1,a.2,b.1,b.2]
  omega

theorem Emits.compose {p : Evaluation B} {q : B → Evaluation C} (a : p.Emits y n)
    (b : (q y).Emits z m) : (p.compose q).Emits z (n+m+1) := by
  simp [Emits,Evaluation.compose,a.1,a.2,b.1,b.2]
  omega

theorem Emits.keep {p : Evaluation B} {q : A × B → Evaluation C} (a : p.Emits y n)
    (b : (q (x,y)).Emits z m) : (keep x p q).Emits z (n+m+3) := by
  simp [Emits,Evaluation.keep,a.1,a.2,b.1,b.2]
  omega

theorem Emits.cond {p : Evaluation Bool} {q v : Unit → Evaluation B}
    {u : Bool} {w : B} (a : p.Emits u r)
    (b : (q ()).Emits y n) (c : (v ()).Emits w m) :
    (p.cond q v).Emits (if u then y else w) (r+1+if u then n else m) := by
  cases u <;> simp [Emits,Evaluation.cond,a.1,a.2,b.1,b.2,c.1,c.2] <;> omega

theorem Emits.option {p : Evaluation (Option C)} {q : Unit → Evaluation B}
    {v : C → Evaluation B} {u : Option C} {w : C → B} {l : C → ℕ} (a : p.Emits u r)
    (b : (q ()).Emits y n) (c : ∀ i, (v i).Emits (w i) (l i)) :
    (p.option q v).Emits (match (generalizing := false) u with | none => y | some i => w i)
      (r+3+match (generalizing := false) u with | none => n | some i => l i) := by
  cases u <;> simp [Emits,Evaluation.option,a.1,a.2,b.1,b.2,
    fun i => (c i).1,fun i => (c i).2] <;> omega

theorem Emits.either {p : Evaluation (C ⊕ D)} {q : C → Evaluation B}
    {v : D → Evaluation B} {u : C ⊕ D} {g : C → B} {w : D → B}
    {j : C → ℕ} {l : D → ℕ} (a : p.Emits u r)
    (b : ∀ i, (q i).Emits (g i) (j i)) (c : ∀ i, (v i).Emits (w i) (l i)) :
    (p.either q v).Emits (Sum.elim g w u) (r+3+Sum.elim j l u) := by
  cases u <;> simp [Emits,Evaluation.either,a.1,a.2,fun i => (b i).1,
    fun i => (b i).2,fun i => (c i).1,fun i => (c i).2] <;> omega

end Evaluation

end FastLDMI.Steps
