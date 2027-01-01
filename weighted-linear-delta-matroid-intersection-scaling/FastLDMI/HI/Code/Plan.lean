import FastLDMI.HI.Code.Estimate

/-!
# Programs together with verified time bounds
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R K A B C D U : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq R]

structure Plan (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
    {A B : Type} (f : A → B) (bound : A → ℕ) where
  time : A → ℕ
  run : Run z K f time
  le : ∀ x, time x ≤ bound x

variable [Field K] [DecidableEq K] {z : Schedule T I R} {n m : ℕ}
    {f : A → B} {g : A → C} {s t u v : A → ℕ}

def Cell.plan (p : Cell z K f n) : Plan z K f (fun _ => n) :=
  ⟨p.time,.cell p,p.le⟩

namespace Plan
def cap (p : Plan z K f t) (h : ∀ a, t a ≤ u a) : Plan z K f u :=
  ⟨p.time,p.run,fun a => (p.le a).trans (h a)⟩

def cast {k : A → B} (p : Plan z K f t) (h : ∀ a, f a = k a) : Plan z K k t :=
  ⟨p.time,funext h ▸ p.run,p.le⟩

def fit {k : A → B} (p : Plan z K f t) (eq : ∀ a, f a = k a)
    (h : ∀ a, t a ≤ u a) : Plan z K k u := (p.cast eq).cap h

def seq {k : B → C} {b : B → ℕ} (p : Plan z K f t) (q : Plan z K k b) :
    Plan z K (fun x => k (f x)) (fun x => t x + b (f x) + 1) :=
  ⟨_,.seq p.run q.run,fun x => Nat.add_le_add_right (Nat.add_le_add (p.le x) (q.le _)) _⟩

def pair (p : Plan z K f t) (q : Plan z K g u) :
    Plan z K (fun x => (f x,g x)) (fun x => t x + u x + 2) :=
  ⟨_,.pair p.run q.run,fun x => Nat.add_le_add_right (Nat.add_le_add (p.le x) (q.le x)) _⟩

def letIn {k : A × B → C} {b : A × B → ℕ} (p : Plan z K f t) (q : Plan z K k b) :=
  ((Cell.input z K A).plan.pair p).seq q

def first (p : Plan z K f t) (C : Type) := (Cell.left z K A C).plan.seq p
def last (p : Plan z K f t) (C : Type) := (Cell.right z K C A).plan.seq p

def use {k : B → C} (p : Plan z K f t) (a : Atom z K k) := p.seq (Cell.op a).plan
def binary {k : B × C → U} (p : Plan z K f t) (q : Plan z K g u) (a : Atom z K k) :=
  (p.pair q).use a

def branch {h : A → Prop} [DecidablePred h] {k : A → B}
    (p : Plan z K h s) (q : Plan z K f t) (r : Plan z K k u) :
    Plan z K (fun x => if h x then f x else k x)
      (fun x => s x + 1 + if h x then t x else u x) := by
  refine ⟨_,.branch p.run q.run r.run,fun x => ?_⟩
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add_right (p.le x) _)
    (by split; exact q.le _; exact r.le _)

def option {h : A → Option C} {k : A × C → B} {b : A × C → ℕ}
    (p : Plan z K h s) (q : Plan z K f t) (r : Plan z K k b) :
    Plan z K (fun x => match h x with | none => f x | some y => k (x,y))
      (fun x => s x + 3 + match h x with | none => t x | some y => b (x,y)) := by
  refine ⟨_,.option p.run q.run r.run,fun x => ?_⟩
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add_right (p.le x) _)
    (by cases h x; exact q.le _; exact r.le _)

def cases {h : A → C ⊕ D} {j : A × C → B} {k : A × D → B}
    {a : A × C → ℕ} {b : A × D → ℕ}
    (p : Plan z K h s) (q : Plan z K j a) (r : Plan z K k b) :
    Plan z K (fun x => match h x with | inl y => j (x,y) | inr y => k (x,y))
      (fun x => s x + 3 + match h x with | inl y => a (x,y) | inr y => b (x,y)) := by
  refine ⟨_,.cases p.run q.run r.run,fun x => ?_⟩
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add_right (p.le x) _)
    (by cases h x; exact q.le _; exact r.le _)

end Plan
end FastLDMI.HI.Code
