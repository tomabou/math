import FastLDMI.Numeric.Select

/-!
# Costed numerical pseudocode

A bit array is represented by a finite set of indices. A table is represented
by its function on indices. Reading a reference to either does not read any
of its cells. The only ways to construct a new table or bit array are loops
over scalar bodies. Even if two cell values happen to agree, both writes
are charged. The tree constructor writes the eight field references.

The first index of a program is a proved static bound. The second is the
computed value as a function of the input. Actual running time is defined
separately, along exactly the same branches and accumulator sequence.
-/

namespace FastLDMI.Numeric

abbrev Mask (m : ℕ) := Finset (Fin m)
abbrev HeapTree (t m : ℕ) := Tree (Fin t) (Fin m)

namespace Machine

variable {A B C : Type} {t m : ℕ}

/-- Only scalar values in this enumeration may be compared in a single
equality test. In particular the type of a table is not here. -/
inductive Scalar : (A : Type) → [DecidableEq A] → Type 1 where
  | index {m : ℕ} : Scalar (Fin m)
  | nat : Scalar ℕ
  | bool : Scalar Bool
  | rule : Scalar Rule

inductive Atom : {A B : Type} → (A → B) → Type 1 where
  | copy {A} : Atom (@id A)
  | left {A B} : Atom (@Prod.fst A B)
  | right {A B} : Atom (@Prod.snd A B)
  | read {A m} : Atom (fun x : (Fin m → A) × Fin m => x.1 x.2)
  | test {m} : Atom (fun x : Mask m × Fin m => decide (x.2 ∈ x.1))
  | eq {A} [DecidableEq A] : Scalar A → Atom (fun x : A × A => decide (x.1 = x.2))
  | low {A} (n : ℕ) (small : n ≤ 256) : Atom (fun _ : A => n)
  | flag {A} (b : Bool) : Atom (fun _ : A => b)
  | tag {A} (r : Rule) : Atom (fun _ : A => r)
  | plus : Atom (fun x : ℕ × ℕ => x.1 + x.2)
  | minus : Atom (fun x : ℕ × ℕ => x.1 - x.2)
  | times : Atom (fun x : ℕ × ℕ => x.1 * x.2)
  | le : Atom (fun x : ℕ × ℕ => decide (x.1 ≤ x.2))
  | lt : Atom (fun x : ℕ × ℕ => decide (x.1 < x.2))
  | integer : Atom (fun x : ℕ => (x : ℤ))
  | and : Atom (fun x : Bool × Bool => x.1 && x.2)
  | or : Atom (fun x : Bool × Bool => x.1 || x.2)
  | xor : Atom (fun x : Bool × Bool => Bool.xor x.1 x.2)
  | not : Atom Bool.not
  | none {A B} : Atom (fun _ : A => (Option.none : Option B))
  | some {A} : Atom (@Option.some A)
  | verts {t m} : Atom (fun B : HeapTree t m => B.verts)
  | edges {t m} : Atom (fun B : HeapTree t m => B.edges)
  | src {t m} : Atom (fun B : HeapTree t m => B.src)
  | dst {t m} : Atom (fun B : HeapTree t m => B.dst)
  | shade {t m} : Atom (fun B : HeapTree t m => B.shade)
  | side {t m} : Atom (fun B : HeapTree t m => B.side)
  | pos {t m} : Atom (fun B : HeapTree t m => B.pos)
  | len {t m} : Atom (fun B : HeapTree t m => B.len)

open Finset

inductive Code : {A B : Type} → ℕ → (A → B) → Type 1 where
  | atom {A B} {f : A → B} : Atom f → Code 1 f
  | pair {A B C a b} {f : A → B} {g : A → C} :
      Code a f → Code b g → Code (a+b+2) (fun x => (f x,g x))
  | seq {A B C a b} {f : A → B} {g : B → C} :
      Code a f → Code b g → Code (a+b+1) (fun x => g (f x))
  | bind {A B C a b} {f : A → B} {g : A × B → C} :
      Code a f → Code b g → Code (a+b+3) (fun x => g (x,f x))
  | branch {A B a b c} {p : A → Bool} {f g : A → B} :
      Code c p → Code a f → Code b g →
      Code (c+1+a+b) (fun x => if p x then f x else g x)
  | option {A B C a b c} {f : A → Option C} {g : A → B} {h : A × C → B} :
      Code a f → Code b g → Code c h →
      Code (a+3+b+c) (fun x => match f x with | none => g x | some y => h (x,y))
  | table {A B k} (m : ℕ) {f : A × Fin m → B} :
      Code k f → Code (4+m*(k+4)) (fun x i => f (x,i))
  | mask {A k} (m : ℕ) {p : A × Fin m → Bool} :
      Code k p →
      Code (4+m*(k+4)) (fun x => univ.filter (fun i => p (x,i)))
  | forward {A B a b} (m : ℕ) {f : A → B} {g : (A × Fin m) × B → B} :
      Code a f → Code b g → Code (a+4+m*(b+4))
        (fun x => (List.finRange m).foldl (fun y i => g ((x,i),y)) (f x))
  | backward {A B a b} (m : ℕ) {f : A → B} {g : (A × Fin m) × B → B} :
      Code a f → Code b g → Code (a+4+m*(b+4))
        (fun x => (List.finRange m).foldr (fun i y => g ((x,i),y)) (f x))
  | tree {A t m a b c d e f g h}
      {v w : A → Mask m} {l r : A → Fin m → Fin m} {s : A → Fin m → Bool}
      {u : A → Fin m → Fin m → Bool} {p : A → Fin t → Fin m} {n : A → Fin m → ℕ} :
      Code a v → Code b w → Code c l → Code d r → Code e s → Code f u → Code g p → Code h n →
      Code (a+b+c+d+e+f+g+h+8) (fun x => Tree.mk (v x) (w x) (l x) (r x) (s x) (u x) (p x) (n x))

namespace Code

variable {a b k : ℕ} {f : A → B}

/-- Equality of denotations is an ordinary transport in the indexed type. -/
def asFunction {g : A → B} (p : Code a f) (eq : ∀ x, f x = g x) : Code a g :=
  (funext eq : f = g) ▸ p

def visits (m : ℕ) (cost : Fin m → ℕ) :=
  4 + ((List.finRange m).map (fun i => cost i + 4)).sum

/-- Actual loop charges for a stateful forward scan. -/
def forwardTime (g : B → Fin m → B) (cost : B → Fin m → ℕ) (y : B) :
    List (Fin m) → ℕ
  | [] => 4
  | i::is => cost y i + 4 + forwardTime g cost (g y i) is

/-- For descending loops the last index is evaluated first. -/
def backwardTime (g : Fin m → B → B) (cost : Fin m → B → ℕ) (y : B) :
    List (Fin m) → ℕ
  | [] => 4
  | i::is => backwardTime g cost y is + (cost i (is.foldr g y) + 4)

def time {A B k} {f : A → B} (p : Code k f) (x : A) : ℕ :=
  match p with
  | .atom _ => 1
  | .pair p q => p.time x + q.time x + 2
  | .seq (f:=g) p q => p.time x + q.time (g x) + 1
  | .bind (f:=g) p q => p.time x + q.time (x,g x) + 3
  | .branch (p:=t) p q r => p.time x + 1 + if t x then q.time x else r.time x
  | .option (f:=g) p q r => p.time x + 3 +
      match g x with | none => q.time x | some y => r.time (x,y)
  | .table m p => visits m fun i => p.time (x,i)
  | .mask m p => visits m fun i => p.time (x,i)
  | @forward _ _ _ _ m u g p q => p.time x +
      forwardTime (fun y i => g ((x,i),y)) (fun y i => q.time ((x,i),y)) (u x) (List.finRange m)
  | @backward _ _ _ _ m g h p q => p.time x +
      backwardTime (fun i y => h ((x,i),y)) (fun i y => q.time ((x,i),y)) (g x) (List.finRange m)
  | .tree p q r s u v w z =>
      p.time x + q.time x + r.time x + s.time x + u.time x + v.time x + w.time x + z.time x + 8

theorem visits_le {cost : Fin m → ℕ} (h : ∀ i, cost i ≤ k) :
    visits m cost ≤ 4+m*(k+4) := by
  have gen (is : List (Fin m)) : (is.map (fun i => cost i + 4)).sum ≤ is.length*(k+4) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have := h i
      omega
  exact Nat.add_le_add_left (by simpa using gen (List.finRange m)) _

theorem forward_le {g : B → Fin m → B} {cost : B → Fin m → ℕ}
    (h : ∀ y i, cost y i ≤ k) (y : B) (is : List (Fin m)) :
    forwardTime g cost y is ≤ 4+is.length*(k+4) := by
  induction is generalizing y with
  | nil => simp [forwardTime]
  | cons i is ih =>
    simp only [forwardTime,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := h y i
    have := ih (g y i)
    omega

theorem backward_le {g : Fin m → B → B} {cost : Fin m → B → ℕ}
    (h : ∀ i y, cost i y ≤ k) (y : B) (is : List (Fin m)) :
    backwardTime g cost y is ≤ 4+is.length*(k+4) := by
  induction is with
  | nil => simp [backwardTime]
  | cons i is ih =>
    simp only [backwardTime,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := h i (is.foldr g y)
    omega

theorem time_le (p : Code k f) (x : A) : p.time x ≤ k := by
  induction p with
  | atom => exact Nat.le_refl _
  | pair _ _ h₁ h₂ | seq _ _ h₁ h₂ | bind _ _ h₁ h₂ =>
    exact Nat.add_le_add_right (Nat.add_le_add (h₁ _) (h₂ _)) _
  | branch p q r hp hq hr =>
    simp only [time]
    have := hp x
    have := hq x
    have := hr x
    split <;> omega
  | option p q r hp hq hr =>
    simp only [time]
    have := hp x
    split
    · have := hq x
      omega
    · rename_i y _
      have := hr (x,y)
      omega
  | table m p h | mask m p h =>
    exact visits_le (fun _ => h _)
  | forward m p q hp hq =>
    simp only [time,Nat.add_assoc]
    apply Nat.add_le_add (hp x)
    simpa using forward_le (fun y i => hq ((x,i),y)) _ (List.finRange m)
  | backward m p q hp hq =>
    simp only [time,Nat.add_assoc]
    apply Nat.add_le_add (hp x)
    simpa using backward_le (fun i y => hq ((x,i),y)) _ (List.finRange m)
  | tree p q r s u v w z a b c d e f g h =>
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (a x) (b x)) (c x)) (d x)) (e x)) (f x)) (g x)) (h x)) _

def run (p : Code k f) (x : A) (y : B) (t : ℕ) : Prop := y = f x ∧ t = p.time x

theorem total (p : Code k f) (x : A) : ∃ t, p.run x (f x) t ∧ t ≤ k :=
  ⟨_,⟨rfl,rfl⟩,p.time_le _⟩

theorem deterministic (p : Code k f) (x : A) {y z t u} (a : p.run x y t) (b : p.run x z u) :
    y = z ∧ t = u := ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

end Code
end Machine
end FastLDMI.Numeric
