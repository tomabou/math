import GMP.Time.Access
import Mathlib.Basic.ExistsUnique

/-!
# Uniform checked pseudocode

The judgment is indexed by the function returning the value and cost
together. Its constructors are the only compilation rules. In particular
there is no rule to quote an arbitrary Lean function, set a cost, read
the accumulated cost as data, or make a free snapshot of a buffer.
Loop counts are indices previously computed in the program. A pass
through a loop checks its body on the current, uniquely owned tuple.
-/

namespace GMP.Cost

section
variable {W X Y Z : Type}

/-- Local use of a procedure on the second part of a tuple. -/
def frame (p : X → Run Y) (w : W × X) : Run (W × Y) :=
  let z := p w.2
  ((w.1,z.1),z.2)

/-- Keep the existing data while allocating a fresh table. -/
def extend (x : X) (n : ℕ) (v : Y) : Run (X × Array Y) :=
  let a := alloc n v
  ((x,a.1),a.2)

/-- Update the single buffer at the right end of the working tuple. -/
def edit (x : X × Array Y) (i : ℕ) (v : Y) : Run (X × Array Y) :=
  let a := write x.2 i v
  ((x.1,a.1),a.2)

end

/-- A cell can also hold an owned reference or a fixed tuple of
references. Unlike scalars these can only be moved. -/
inductive Cell (F : Type) : Type → Prop
  | scalar {Y} : Scalar F Y → Cell F Y
  | sparse : Cell F Sparse
  | ref {Y} : Cell F Y → Cell F (Array Y)
  | pair {Y Z} : Cell F Y → Cell F Z → Cell F (Y × Z)

section
variable {Y : Type}

/-- Issue the next array name and initialize its used length to zero. -/
def newArray (_ : Unit) : Run (Array Y) := (#[],3)

/-- Read the used length, store one cell at that index, increment the
length and write it back. Logical arrays have separate index spaces.
No operation on the existing cells occurs. -/
def appendCell (x : Array Y × Y) : Run (Array Y) := (x.1.push x.2,4)

/-- Read the length, check the index and branch. On success read one
cell and overwrite it. The old and new values change owners. -/
def exchangeCell (x : ℕ × Array Y × Y) : Run (Array Y × Y) :=
  if h : x.1 < x.2.1.size then ((x.2.1.set x.1 x.2.2 h,x.2.1[x.1]),5)
  else (x.2,3)

end

inductive Checked (F : Type) [Field F] [DecidableEq F] :
    {X Y : Type} → (X → Run Y) → Prop
  | value {X Y} {p : X → Y} :
      Move F p → Checked F (fun x => ret (p x))
  | observe {X Y} {p : X → Run Y} :
      Expr F p → Checked F p
  | input {X Y Z} {p : X → Y} {q : Y → Run Z} :
      Move F p → Checked F q → Checked F (fun x => q (p x))
  | output {X Y Z} {p : X → Run Y} {q : Y → Z} :
      Checked F p → Move F q → Checked F (fun x => (q (p x).1,(p x).2))
  | frame {W X Y} {p : X → Run Y} :
      Checked F p → Checked F (Cost.frame (W := W) p)
  | branch {X Y} {b : X → Run Bool} {p q : X → Run Y} :
      Expr F b → Checked F p → Checked F q →
        Checked F (fun x => Cost.branch (b x) (fun _ => p x) (fun _ => q x))
  | bind {X Y Z} {p : X → Run Y} {q : X × Y → Run Z} :
      Expr F p → Checked F q → Checked F (fun x => Cost.bind (p x) (fun y => q (x,y)))
  | invoke {X W Y Z} {a : X → W} {p : W → Run Y} {q : X × Y → Run Z} :
      Scalar F W → View F a → Checked F p → Checked F q →
        Checked F (fun x => Cost.bind (p (a x)) (fun y => q (x,y)))
  | pipe {X Y Z} {p : X → Run Y} {q : Y → Run Z} :
      Checked F p → Checked F q → Checked F (fun x => Cost.bind (p x) q)
  | alloc {X Y} {n : X → ℕ} {v : X → Y} :
      Scalar F Y → View F n → View F v → Checked F (fun x => Cost.alloc (n x) (v x))
  | extend {X Y} {n : X → ℕ} {v : X → Y} :
      Scalar F Y → View F n → View F v →
        Checked F (fun x => Cost.extend x (n x) (v x))
  | write {X Y} {i : X × Array Y → ℕ} {v : X × Array Y → Y} :
      Scalar F Y → View F i → View F v →
        Checked F (fun x : X × Array Y => Cost.write x.2 (i x) (v x))
  | edit {X Y} {i : X × Array Y → ℕ} {v : X × Array Y → Y} :
      Scalar F Y → View F i → View F v →
        Checked F (fun x => Cost.edit x (i x) (v x))
  | update {X W Y} {a : X → W × Array Y} {i : X → ℕ} {v : X → Y} :
      Scalar F Y → Move F a → View F i → View F v →
        Checked F (fun x => Cost.edit (a x) (i x) (v x))
  | store {X Y} {a : X → Array Y} {i : X → ℕ} {v : X → Y} :
      Scalar F Y → Move F a → View F i → View F v →
        Checked F (fun x => Cost.write (a x) (i x) (v x))
  | fresh :
      (∀ n (a : Array ℕ), a.size = 3*n → Sparse.Models (Sparse.reserve n).1 (n,0,a)) →
      Checked F Cost.Sparse.reserve
  | sparseWrite {p : Backing × ℕ × ℕ → Run Backing} :
      Checked F p → (∀ s a, Sparse.Models s a → ∀ i v,
        Sparse.Models (Cost.Sparse.setAt (s,i,v)).1 (p (a,i,v)).1 ∧
        (p (a,i,v)).2 = (Cost.Sparse.setAt (s,i,v)).2) → Checked F Cost.Sparse.setAt
  | newArray {Y} : Cell F Y → Checked F (Cost.newArray (Y := Y))
  | appendCell {Y} : Cell F Y → Checked F (Cost.appendCell (Y := Y))
  | exchangeCell {Y} : Cell F Y → Checked F (Cost.exchangeCell (Y := Y))
  | loop {X} {n : X → ℕ} {body : ℕ × X → Run X} :
      View F n → Checked F body →
        Checked F (fun x => Cost.loop (n x) (fun i s => body (i,s)) x)
  | repeatUntil {X} {n : X → ℕ} {body : ℕ × X → Run (X × Bool)} :
      View F n → Checked F body →
        Checked F (fun x => Cost.repeatUntil (n x) (fun i s => body (i,s)) x)

/-- A single program works at every input size. Syntax checking concerns
the complete value-and-cost function, so proofs about either projection
apply to one and the same run. -/
structure Routine (F X Y : Type) [Field F] [DecidableEq F] where
  run : X → Run Y
  checked : Checked F run

namespace Routine
variable {X Y Z : Type}

variable {F : Type} [Field F] [DecidableEq F]

def pipe (p : Routine F X Y) (q : Routine F Y Z) : Routine F X Z :=
  ⟨fun x => bind (p.run x) q.run,.pipe p.checked q.checked⟩

theorem pipe_val (p : Routine F X Y) (q : Routine F Y Z) (x : X) :
    (p.pipe q |>.run x).1 = (q.run (p.run x).1).1 := rfl

theorem pipe_cost (p : Routine F X Y) (q : Routine F Y Z) (x : X) :
    (p.pipe q |>.run x).2 = (p.run x).2 + (q.run (p.run x).1).2 + 1 := rfl

/-- A total, deterministic evaluation, with no oracle for termination. -/
theorem terminates (p : Routine F X Y) (x : X) : ∃! z, p.run x = z :=
  ⟨_,rfl,fun _ h => h.symm⟩

end Routine
end GMP.Cost
