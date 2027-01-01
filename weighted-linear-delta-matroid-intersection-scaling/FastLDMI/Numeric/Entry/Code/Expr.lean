import FastLDMI.Numeric.Entry.Code.Base

/-!
# Table loops and structured expressions at a digit entry

Each table body has access to its scalar index and input references.
The two branches of a tagged input are evaluated separately. Conversions
between encodings are by a single subtraction after a size comparison.
-/

namespace FastLDMI.Numeric.Entry.Code

open Sum

namespace Key

variable {A : Type}

def visit {A} (k : Key A) (cost : A → ℕ) : ℕ :=
  match k with
  | .ix n => Scaling.Code.visits n cost
  | .sum a b => a.visit (fun i => cost (inl i)) + b.visit (fun i => cost (inr i)) + 2

def full {A} (k : Key A) (work : ℕ) : ℕ :=
  match k with
  | .ix n => 4 + n * (work + 4)
  | .sum a b => a.full work + b.full work + 2

theorem visit_le (k : Key A) {cost : A → ℕ} {work : ℕ} (h : ∀ i, cost i ≤ work) :
    k.visit cost ≤ k.full work := by
  induction k with
  | ix n => exact Scaling.Code.visits_le h
  | sum a b i j =>
    exact Nat.add_le_add_right (Nat.add_le_add (i (fun x => h (inl x))) (j (fun x => h (inr x)))) _

end Key

/-- Read the scalar, compare with the first length and tag the answer.
The right branch also subtracts the first length. -/
def unpackTicks {m n : ℕ} (x : Fin (m+n)) := if x.val < m then 3 else 4

inductive Expr (K : Type) [Field K] : {A B : Type} → (A → B) → Type 1 where
  | atom {A B} {f : A → B} : Op K f → Expr K f
  | pair {A B C} {f : A → B} {g : A → C} :
      Expr K f → Expr K g → Expr K (fun x => (f x,g x))
  | seq {A B C} {f : A → B} {g : B → C} :
      Expr K f → Expr K g → Expr K (fun x => g (f x))
  | save {A B C} {f : A → B} {g : A × B → C} :
      Expr K f → Expr K g → Expr K (fun x => g (x,f x))
  | same {A B} (e : DecidableEq B) {f g : A → B} : Key B →
      Expr K f → Expr K g → Expr K (fun x => @decide (f x = g x) (e _ _))
  | unpack {m n} :
      Expr K (fun x : Fin (m+n) => (finSumFinEquiv (m:=m) (n:=n)).symm x)
  | branch {A B} {p : A → Bool} {f g : A → B} :
      Expr K p → Expr K f → Expr K g →
      Expr K (fun x => if p x then f x else g x)
  | either {A B C D} {f : A → B ⊕ C} {u : A × B → D} {v : A × C → D} :
      Expr K f → Expr K u → Expr K v →
      Expr K (fun x => Sum.elim (fun i => u (x,i)) (fun j => v (x,j)) (f x))
  | table {A B I} (k : Key I) {f : A × I → B} :
      Expr K f → Expr K (fun x i => f (x,i))
  | sum {A m} {f : A × Fin m → K} :
      Expr K f → Expr K (fun x => ∑ i, f (x,i))
  | mask {A m} {p : A × Fin m → Bool} :
      Expr K p → Expr K (fun x => Finset.univ.filter fun i => p (x,i))
  | tree {A T V}
      {v w : A → Finset V} {l r : A → V → V} {s : A → V → Bool}
      {u : A → V → V → Bool} {p : A → T → V} {n : A → V → ℕ} :
      Expr K v → Expr K w → Expr K l → Expr K r → Expr K s → Expr K u →
      Expr K p → Expr K n →
      Expr K (fun x => Tree.mk (v x) (w x) (l x) (r x) (s x) (u x) (p x) (n x))
  | initial {A T V I} {b : A → Tree T V} {s : A → I → V}
      {m : A → LDMI.Mat (Axes T I) K} {p : A → Axes T I → ℤ} :
      Expr K b → Expr K s → Expr K m → Expr K p →
      Expr K (fun x => Initial.mk (b x) (s x) (m x) (p x))
  | correct {A B} {f g : A → B} :
      Expr K f → (∀ x, f x = g x) → Expr K g

namespace Expr
variable {A B K : Type} [Field K] {f : A → B}

def time {A B} {f : A → B} (p : Expr K f) (x : A) : ℕ :=
  match p with
  | .atom _ => 1
  | .pair a b => a.time x + b.time x + 2
  | .seq (f:=g) a b => a.time x + b.time (g x) + 1
  | .save (f:=g) a b => a.time x + b.time (x,g x) + 3
  | .same (f:=u) (g:=v) _ k a b => a.time x + b.time x + k.time (u x) (v x)
  | .unpack (m:=m) (n:=n) => unpackTicks (m:=m) (n:=n) x
  | .branch (p:=t) a b c => a.time x + 1 + if t x then b.time x else c.time x
  | .either (f:=g) a b c => a.time x + 4 +
      Sum.elim (fun i => b.time (x,i)) (fun j => c.time (x,j)) (g x)
  | .table k a => k.visit (fun i => a.time (x,i))
  | .sum (m:=m) a => Scaling.Code.visits m (fun i => a.time (x,i))
  | .mask (m:=m) a => Scaling.Code.visits m (fun i => a.time (x,i))
  | .tree a b c d e p g h =>
      a.time x + b.time x + c.time x + d.time x + e.time x + p.time x + g.time x + h.time x + 8
  | .initial a b c d => a.time x + b.time x + c.time x + d.time x + 4
  | .correct p _ => p.time x

def bound {A B} {f : A → B} (p : Expr K f) : ℕ :=
  match p with
  | .atom _ => 1
  | .pair a b => a.bound + b.bound + 2
  | .seq a b => a.bound + b.bound + 1
  | .save a b => a.bound + b.bound + 3
  | .same _ k a b => a.bound + b.bound + k.bound
  | .unpack => 4
  | .branch a b c => a.bound + 1 + b.bound + c.bound
  | .either a b c => a.bound + 4 + b.bound + c.bound
  | .table k a => k.full a.bound
  | .sum (m:=m) a => 4 + m*(a.bound+4)
  | .mask (m:=m) a => 4 + m*(a.bound+4)
  | .tree a b c d e p g h =>
      a.bound + b.bound + c.bound + d.bound + e.bound + p.bound + g.bound + h.bound + 8
  | .initial a b c d => a.bound + b.bound + c.bound + d.bound + 4
  | .correct p _ => p.bound

theorem time_le (p : Expr K f) (x : A) : p.time x ≤ p.bound := by
  induction p with
  | atom => exact le_rfl
  | pair _ _ a b | seq _ _ a b | save _ _ a b =>
    exact Nat.add_le_add_right (Nat.add_le_add (a _) (b _)) _
  | same _ k _ _ a b =>
    exact Nat.add_le_add (Nat.add_le_add (a _) (b _)) (k.time_le ..)
  | unpack => simp [time,bound,unpackTicks]; split <;> omega
  | branch p q r a b c =>
    have := a x
    have := b x
    have := c x
    simp only [time,bound]
    split <;> omega
  | @either _ _ _ _ g _ _ p q r a b c =>
    simp only [time,bound]
    have := a x
    cases g x with
    | inl i => have := b (x,i); simp only [Sum.elim_inl]; omega
    | inr i => have := c (x,i); simp only [Sum.elim_inr]; omega
  | table k p h => exact k.visit_le (fun _ => h _)
  | sum p h | mask p h => exact Scaling.Code.visits_le (fun _ => h _)
  | tree _ _ _ _ _ _ _ _ a b c d e f g h =>
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (a _) (b _)) (c _)) (d _)) (e _)) (f _)) (g _)) (h _)) _
  | initial _ _ _ _ a b c d =>
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (a _) (b _)) (c _)) (d _)) _
  | correct _ _ ih => exact ih _

def run (p : Expr K f) : Scaling.Task A B := fun x y k => y = f x ∧ k = p.time x

theorem deterministic (p : Expr K f) : p.run.Deterministic := by
  rintro _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem done (p : Expr K f) (x : A) : p.run.Under x (f x) p.bound :=
  ⟨_,⟨rfl,rfl⟩,p.time_le x⟩

end Expr
end FastLDMI.Numeric.Entry.Code
