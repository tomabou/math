import Std

/-!
# Costed pseudocode for the outer scaling loop

`Code f` is first-order straight-line code with branching and counted table
loops. The index `f` specifies its value, and `Code.time` follows precisely
the same branches on the same data. A table is a reference to cells already
written by tabulation or supplied as input. There is no constant for arbitrary
data or constructor lifting an arbitrary function to a unit operation.

`Script` adds while loops and two calls to the inner digit algorithm. Their
executions are parameters of the composition theorem. A proof about a closed
algorithm has to instantiate both with independently verified executions.
-/

namespace FastLDMI.Scaling

abbrev Task (A B : Type) := A → B → Nat → Prop

variable {A B C : Type} {m : Nat}

/-- Single operations on scalars, indices or references. The only division
used by the program is division by two on an even power of two. -/
inductive Atom : {A B : Type} → (A → B) → Type 1 where
  | copy {A : Type} : Atom (@id A)
  | left {A B : Type} : Atom (@Prod.fst A B)
  | right {A B : Type} : Atom (@Prod.snd A B)
  | read {m : Nat} {A : Type} :
      Atom (fun x : (Fin m → A) × Fin m => x.1 x.2)
  | small {A : Type} (n : Nat) (h : n ≤ 256) : Atom (fun _ : A => (n : Int))
  | plus : Atom (fun x : Int × Int => x.1 + x.2)
  | minus : Atom (fun x : Int × Int => x.1 - x.2)
  | times : Atom (fun x : Int × Int => x.1 * x.2)
  | half : Atom (fun x : Int => x / 2)
  | lt : Atom (fun x : Int × Int => decide (x.1 < x.2))
  | le : Atom (fun x : Int × Int => decide (x.1 ≤ x.2))
  | not : Atom Bool.not
  | and : Atom (fun x : Bool × Bool => x.1 && x.2)

/-- Full scan with one accumulation and a loop test for every index.
The conjunction never short-circuits the accounting of the scan. -/
def scanAnd (v : Fin m → Bool) : Bool :=
  (List.finRange m).foldl (fun z i => z && v i) true

theorem scanAnd_iff (v : Fin m → Bool) :
    scanAnd v = true ↔ ∀ i, v i = true := by
  have gen (xs : List (Fin m)) (a : Bool) :
      xs.foldl (fun z i => z && v i) a = true ↔ a = true ∧ ∀ i ∈ xs, v i = true := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih, and_assoc]
  simp [scanAnd, gen]

/-- The body of a table loop sees the environment and one index. -/
inductive Code : {A B : Type} → (A → B) → Type 1 where
  | atom {A B} {f : A → B} : Atom f → Code f
  | pair {A B C} {f : A → B} {g : A → C} :
      Code f → Code g → Code (fun x => (f x, g x))
  | seq {A B C} {f : A → B} {g : B → C} :
      Code f → Code g → Code (fun x => g (f x))
  | bind {A B C} {f : A → B} {g : A × B → C} :
      Code f → Code g → Code (fun x => g (x, f x))
  | cond {A B} {h : A → Bool} {f g : A → B} :
      Code h → Code f → Code g → Code (fun x => if h x then f x else g x)
  | table {A B} (m : Nat) {f : A × Fin m → B} :
      Code f → Code (fun x i => f (x, i))
  | all {A} (m : Nat) {f : A × Fin m → Bool} :
      Code f → Code (fun x => scanAnd fun i => f (x, i))

namespace Code

variable {f : A → B}

/-- Loop overhead counts starting and closing the scan plus indexing, a
loop test, increment and a write or conjunction at every place. -/
def visits (m : Nat) (c : Fin m → Nat) :=
  4 + ((List.finRange m).map (fun i => c i + 4)).sum

theorem visits_le {c : Fin m → Nat} {k : Nat} (h : ∀ i, c i ≤ k) :
    visits m c ≤ 4 + m * (k + 4) := by
  have gen (xs : List (Fin m)) :
      (xs.map (fun i => c i + 4)).sum ≤ xs.length * (k + 4) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := h x
      omega
  exact Nat.add_le_add_left (by simpa using gen (List.finRange m)) _

/-- Dynamic number of operations. Pair construction writes two slots. -/
def time {A B : Type} {f : A → B} (p : Code f) (x : A) : Nat :=
  match p with
  | .atom _ => 1
  | .pair a b => a.time x + b.time x + 2
  | .seq (f := g) a b => a.time x + b.time (g x) + 1
  | .bind (f := g) a b => a.time x + b.time (x, g x) + 3
  | .cond (h := h) c a b => c.time x + 1 + if h x then a.time x else b.time x
  | .table m a => visits m (fun i => a.time (x, i))
  | .all m a => visits m (fun i => a.time (x, i))

/-- Static upper bound proved below. -/
def bound {A B : Type} {f : A → B} (p : Code f) : Nat :=
  match p with
  | .atom _ => 1
  | .pair a b => a.bound + b.bound + 2
  | .seq a b => a.bound + b.bound + 1
  | .bind a b => a.bound + b.bound + 3
  | .cond c a b => c.bound + 1 + max a.bound b.bound
  | .table m a => 4 + m * (a.bound + 4)
  | .all m a => 4 + m * (a.bound + 4)

theorem time_le (p : Code f) (x : A) : p.time x ≤ p.bound := by
  induction p with
  | atom => exact Nat.le_refl _
  | pair _ _ h₁ h₂ | seq _ _ h₁ h₂ | bind _ _ h₁ h₂ =>
    exact Nat.add_le_add_right (Nat.add_le_add (h₁ _) (h₂ _)) _
  | cond c a b hc ha hb =>
    simp only [time, bound]
    apply Nat.add_le_add (Nat.add_le_add_right (hc _) _)
    split
    · exact Nat.le_trans (ha _) (Nat.le_max_left ..)
    · exact Nat.le_trans (hb _) (Nat.le_max_right ..)
  | table m a h | all m a h =>
    exact visits_le (fun _ => h _)

def run (p : Code f) : Task A B := fun x y t => y = f x ∧ t = p.time x

end Code

namespace Task

/-- Determinacy includes the actual number of executed operations. -/
def Deterministic (r : Task A B) : Prop :=
  ∀ {x y z s t}, r x y s → r x z t → y = z ∧ s = t

/-- There is a finite derivation producing this value within this bound. -/
def Under (r : Task A B) (x : A) (y : B) (k : Nat) : Prop :=
  ∃ t, r x y t ∧ t ≤ k

def seq (a : Task A B) (b : Task B C) : Task A C :=
  fun x z t => ∃ y u v, a x y u ∧ b y z v ∧ t = u + v + 1

def save (a : Task A B) : Task A (A × B) :=
  fun x z t => ∃ y u, a x y u ∧ z = (x, y) ∧ t = u + 2

/-- Only finite iterations have derivations. The terminal test is billed. -/
inductive Loop {h : A → Bool} (c : Code h) (body : Task A A) : Task A A where
  | stop (x : A) (e : h x = false) : Loop c body x x (c.time x + 1)
  | step {x y z : A} {u v : Nat} (e : h x = true) (a : body x y u)
      (b : Loop c body y z v) : Loop c body x z (c.time x + 1 + u + v)

variable {a : Task A B} {b : Task B C} {d : Task A A} {h : A → Bool}
  {c : Code h} {x : A} {y : B} {z : C} {u v k : Nat}

theorem Deterministic.seq (ha : Deterministic a) (hb : Deterministic b) :
    Deterministic (seq a b) := by
  rintro x z z' t t' ⟨y,u,v,p,q,rfl⟩ ⟨y',u',v',p',q',rfl⟩
  obtain ⟨rfl, rfl⟩ := ha p p'
  obtain ⟨rfl, rfl⟩ := hb q q'
  exact ⟨rfl,rfl⟩

theorem Deterministic.save (ha : Deterministic a) : Deterministic (save a) := by
  rintro x z z' t t' ⟨y,u,p,rfl,rfl⟩ ⟨y',u',p',rfl,rfl⟩
  obtain ⟨rfl, rfl⟩ := ha p p'
  exact ⟨rfl,rfl⟩

theorem Deterministic.loop (hd : Deterministic d) : Deterministic (Loop c d) := by
  intro x y z s t p
  induction p generalizing z t with
  | stop x e =>
    intro q
    cases q with
    | stop => exact ⟨rfl,rfl⟩
    | step e' => simp [e] at e'
  | step e a _ ih =>
    intro q
    cases q with
    | stop _ e' => simp [e] at e'
    | step e' a' b' =>
      obtain ⟨rfl,rfl⟩ := hd a a'
      obtain ⟨rfl,rfl⟩ := ih b'
      exact ⟨rfl,rfl⟩

theorem Under.mono (p : Under a x y u) (h : u ≤ v) : Under a x y v := by
  obtain ⟨s, hs, e⟩ := p
  exact ⟨s, hs, Nat.le_trans e h⟩

theorem Under.seq (p : Under a x y u) (q : Under b y z v) :
    Under (seq a b) x z (u + v + 1) := by
  obtain ⟨s, hs, e⟩ := p
  obtain ⟨t, ht, f⟩ := q
  exact ⟨_, ⟨_,_,_,hs,ht,rfl⟩, Nat.add_le_add_right (Nat.add_le_add e f) _⟩

theorem Under.save (p : Under a x y u) : Under (save a) x (x, y) (u + 2) := by
  obtain ⟨s, hs, e⟩ := p
  exact ⟨_, ⟨_,_,hs,rfl,rfl⟩, Nat.add_le_add_right e _⟩

theorem Under.stop (c : Code h) (d : Task A A) (e : h x = false) :
    Under (Loop c d) x x (c.bound + 1) :=
  ⟨_, .stop x e, Nat.add_le_add_right (c.time_le _) _⟩

theorem Under.step {y z : A} (e : h x = true) (p : Under d x y u)
    (q : Under (Loop c d) y z v) :
    Under (Loop c d) x z (c.bound + 1 + u + v) := by
  obtain ⟨s,hs,a⟩ := p
  obtain ⟨t,ht,b⟩ := q
  exact ⟨_, .step e hs ht,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (c.time_le _) _) a) b⟩

end Task

theorem Code.done {f : A → B} (p : Code f) (x : A) :
    Task.Under p.run x (f x) p.bound := ⟨_, ⟨rfl,rfl⟩, p.time_le x⟩

abbrev Arg (X : Type) (m : Nat) := X × Int × (Fin m → Int)

/-- The initial and subsequent digit subroutines see the fixed environment,
the reset mark, and the table of incoming costs. The latter also receives
the previous output. -/
structure Routines (X S : Type) (m : Nat) where
  first : Task (Arg X m) S
  next : Task (Arg X m × S) S

variable {X S : Type} {P : Routines X S m}

def Routines.Deterministic (r : Routines X S m) :=
  Task.Deterministic r.first ∧ Task.Deterministic r.next

/-- These are the only legal ways of combining the two subroutines. -/
inductive Script (r : Routines X S m) : {A B : Type} → Task A B → Type 1 where
  | localOp {A B} {f : A → B} (p : Code f) : Script r p.run
  | first : Script r r.first
  | next : Script r r.next
  | seq {A B C} {a : Task A B} {b : Task B C} :
      Script r a → Script r b → Script r (Task.seq a b)
  | save {A B} {a : Task A B} : Script r a → Script r (Task.save a)
  | loop {A} {h : A → Bool} (c : Code h) {d : Task A A} :
      Script r d → Script r (Task.Loop c d)

theorem Script.deterministic {r : Task A B} (p : Script P r) (h : P.Deterministic) :
    Task.Deterministic r := by
  induction p with
  | localOp a =>
    rintro x y z s t ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  | first => exact h.1
  | next => exact h.2
  | seq _ _ a b => exact @Task.Deterministic.seq _ _ _ _ _ a b
  | save _ a => exact a.save
  | loop _ _ d => exact d.loop

end FastLDMI.Scaling
