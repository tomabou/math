import WLMI.Fallback.Scan
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unit-cost arithmetic and comparison programs

The only way for data to enter a computation is through the input or
the primitive constructors below. There is no arbitrary Lean function
instruction. Products and sums hold scalars and array handles. The loops
charge control operations and each constructed array cell is paid for.
-/
noncomputable section
namespace WLMI.Model
open Finset

/-- Each constructor acts on one scalar, a pair of scalars or handles.
For example, `read` can retrieve a row handle, never a row comparison.
The two conversions for the lexicographic order only re-tag a pair. -/
inductive Atom (K : Type) [Field K] [DecidableEq K] : {X Y : Type} → (X → Y) → Type 1
  | copy : Atom K (fun x : X => x)
  | fst : Atom K (fun x : X × Y => x.1)
  | snd : Atom K (fun x : X × Y => x.2)
  | nil : Atom K (fun _ : X => (none : Option Y))
  | some : Atom K (@Option.some X)
  | left : Atom K (@Sum.inl X Y)
  | right : Atom K (@Sum.inr X Y)
  | emptyList : Atom K (fun _ : X => ([] : List Y))
  | push : Atom K (fun x : X × List X => x.1 :: x.2)
  | pop : Atom K (fun x : List X => match x with
      | [] => none
      | a :: xs => some (a,xs))
  | read : Atom K (fun x : (Fin n → X) × Fin n => x.1 x.2)
  /-- A two-color array is stored by pairs. These two operations
  change only the static type of its handle, without moving any data. -/
  | colors : Atom K (fun a : Fin n → X × X => fun e : Fin n × Bool =>
      if e.2 then (a e.1).2 else (a e.1).1)
  | entries : Atom K (fun a : (Fin n × Bool) → X => fun i => (a (i,false),a (i,true)))
  | len : Atom K (fun _ : Fin n → X => n)
  | feq : Atom K (fun x : Fin n × Fin n => decide (x.1 = x.2))
  | fle : Atom K (fun x : Fin n × Fin n => decide (x.1 ≤ x.2))
  | val : Atom K (fun x : Fin n => x.val)
  | index (i : Fin n) : Atom K (fun _ : X => i)
  | inside (n : ℕ) : Atom K (fun i : ℕ => if h : i < n then Option.some (⟨i,h⟩ : Fin n) else none)
  | front {m n : ℕ} : Atom K (fun i : Fin m => Fin.castAdd n i)
  | back {m n : ℕ} : Atom K (fun i : Fin n => Fin.natAdd m i)
  | separate {m n : ℕ} : Atom K (fun i : Fin (m+n) => finSumFinEquiv.symm i)
  | combine : Atom K (fun p : Fin m × Fin n => finProdFinEquiv p)
  | quotient : Atom K (fun i : Fin (m*n) => (finProdFinEquiv.symm i).1)
  | rem : Atom K (fun i : Fin (m*n) => (finProdFinEquiv.symm i).2)
  | nzero : Atom K (fun _ : X => (0 : ℕ))
  | oneNat : Atom K (fun _ : X => (1 : ℕ))
  | nadd : Atom K (fun x : ℕ × ℕ => x.1 + x.2)
  | nmul : Atom K (fun x : ℕ × ℕ => x.1 * x.2)
  | ndiv : Atom K (fun x : ℕ × ℕ => x.1 / x.2)
  | nmod : Atom K (fun x : ℕ × ℕ => x.1 % x.2)
  | nsub : Atom K (fun x : ℕ × ℕ => x.1 - x.2)
  | neq : Atom K (fun x : ℕ × ℕ => decide (x.1 = x.2))
  | nle : Atom K (fun x : ℕ × ℕ => decide (x.1 ≤ x.2))
  | izero : Atom K (fun _ : X => (0 : ℤ))
  | ionem : Atom K (fun _ : X => (-1 : ℤ))
  | iadd : Atom K (fun x : ℤ × ℤ => x.1 + x.2)
  | isub : Atom K (fun x : ℤ × ℤ => x.1 - x.2)
  | ile : Atom K (fun x : ℤ × ℤ => decide (x.1 ≤ x.2))
  | kzero : Atom K (fun _ : X => (0 : K))
  | kone : Atom K (fun _ : X => (1 : K))
  | kadd : Atom K (fun x : K × K => x.1 + x.2)
  | ksub : Atom K (fun x : K × K => x.1 - x.2)
  | kmul : Atom K (fun x : K × K => x.1 * x.2)
  | kinv : Atom K (fun x : K => x⁻¹)
  | test : Atom K (fun x : K => decide (x = 0))
  | zero : Atom K (fun _ : X => (0 : ℝ))
  | one : Atom K (fun _ : X => (1 : ℝ))
  | add : Atom K (fun x : ℝ × ℝ => x.1 + x.2)
  | sub : Atom K (fun x : ℝ × ℝ => x.1 - x.2)
  | rtimes : Atom K (fun x : ℝ × ℝ => x.1 * x.2)
  | rinv : Atom K (fun x : ℝ => x⁻¹)
  | le : Atom K (fun x : ℝ × ℝ => decide (x.1 ≤ x.2))
  | lt : Atom K (fun x : ℝ × ℝ => decide (x.1 < x.2))
  | pack : Atom K (fun x : ℝ × ℤ => toLex x)
  | unpack : Atom K (fun x : Key => ofLex x)
  | yes : Atom K (fun _ : X => true)
  | no : Atom K (fun _ : X => false)

/-- Indexed syntax. The function index of an atom is fixed by its constructor. -/
inductive Cmd (K : Type) [Field K] [DecidableEq K] : Type → Type → Type 1
  | atom {f : X → Y} (a : Atom K f) : Cmd K X Y
  | seq (c : Cmd K X Y) (d : Cmd K Y Z) : Cmd K X Z
  | pair (c : Cmd K X Y) (d : Cmd K X Z) : Cmd K X (Y × Z)
  | branch (c : Cmd K X Bool) (a b : Cmd K X Y) : Cmd K X Y
  | option (c : Cmd K X (Option Y)) (a : Cmd K X Z) (b : Cmd K (X × Y) Z) : Cmd K X Z
  | sum (c : Cmd K X (Y ⊕ Z)) (a : Cmd K (X × Y) U) (b : Cmd K (X × Z) U) : Cmd K X U
  | table (n : ℕ) (c : Cmd K (X × Fin n) Y) : Cmd K X (Fin n → Y)
  | stream (n : ℕ) (init : Cmd K X Y) (c : Cmd K (X × Y) (Z × Y)) : Cmd K X (Fin n → Z)
  | fold (n : ℕ) (init : Cmd K X Y) (c : Cmd K (X × Fin n × Y) Y) : Cmd K X Y
  | unwind (s : Cmd K X (List U)) (init : Cmd K X Y)
      (c : Cmd K (X × U × List U × Y) Y) : Cmd K X Y
  | repeatUntil (n : ℕ) (init : Cmd K X Y) (c : Cmd K (X × Y) (Y ⊕ Z)) : Cmd K X (Option Z)
  /-- Run up to the indicated number of primitive operations, with a counter.
  The equivalence with the interruptible execution is proved in `Clock`. -/
  | alarm (fuel : ℕ) (c : Cmd K X Y) : Cmd K X (Option Y)

section
variable {Y Z U : Type u} {n : ℕ}

def addCost (t : ℕ) (y : Y × ℕ) : Y × ℕ := (y.1, t + y.2)

/-- Read the next index, execute the body, write one cell, advance.
The extra initial unit is loop setup. -/
def tableRun (f : Fin n → Y × ℕ) : (Fin n → Y) × ℕ :=
  (fun i => (f i).1, 1 + ∑ i, ((f i).2 + 3))

/-- A fresh result array written in order, with one state transition
per cell. No prefix is passed to the body and there is no array copying.
The finite function describes the completed array. -/
def streamRun (f : Y → (Z × Y) × ℕ) : (n : ℕ) → Y → (Fin n → Z) × ℕ
  | 0, _ => (Fin.elim0,1)
  | n+1, y =>
    let v := f y
    let a := streamRun f n v.1.2
    (Fin.cons v.1.1 a.1, v.2 + 3 + a.2)

def foldRun (f : Fin n → Y → Y × ℕ) (init : Y × ℕ) (xs : List (Fin n)) : Y × ℕ :=
  xs.foldr (fun i y => addCost (y.2 + 3) (f i y.1)) init

/-- Pop one stack node at a time. The element and the handle of the
remaining stack are available to the body, with no indexing into lists. -/
def unwindRun (f : U → List U → Y → Y × ℕ) : List U → Y → Y × ℕ
  | [], y => (y,1)
  | u :: us, y =>
    let v := f u us y
    addCost (v.2 + 3) (unwindRun f us v.1)

def loopRun (f : Y → (Y ⊕ Z) × ℕ) : ℕ → Y → Option Z × ℕ
  | 0, _ => (none,1)
  | k+1, y =>
    let z := f y
    addCost (z.2 + 3) (match z.1 with
      | .inl y' => loopRun f k y'
      | .inr v => (some v,1))

end

variable {K X Y Z U : Type} {n : ℕ} [Field K] [DecidableEq K]

/-- Field inversion is totalized by an explicit zero test. The zero branch
returns the scalar zero and the other branch inverts a nonzero value. -/
def Atom.ticks {f : X → Y} (a : Atom K f) : ℕ :=
  match a with
  | .separate | .pop | .push => 2
  | .kinv | .rinv | .inside _ | .combine => 2
  | _ => 1

theorem Atom.ticks_le {f : X → Y} (a : Atom K f) : a.ticks ≤ 2 := by
  cases a <;> simp [ticks]

/-- The value and the running cost of a single execution. -/
def Cmd.run {X Y : Type} : Cmd K X Y → X → Y × ℕ
  | @Cmd.atom _ _ _ _ _ f a, x => (f x,a.ticks)
  | .seq c d, x =>
    let a := c.run x
    addCost a.2 (d.run a.1)
  | .pair c d, x =>
    let a := c.run x
    let b := d.run x
    ((a.1,b.1), a.2 + b.2 + 1)
  | .branch c a b, x =>
    let t := c.run x
    addCost (t.2 + 1) (if t.1 then a.run x else b.run x)
  | .option c a b, x =>
    let t := c.run x
    addCost (t.2 + 2) (match t.1 with
      | none => a.run x
      | some y => b.run (x,y))
  | .sum c a b, x =>
    let t := c.run x
    addCost (t.2 + 2) (match t.1 with
      | .inl y => a.run (x,y)
      | .inr z => b.run (x,z))
  | .table _ c, x => tableRun (fun i => c.run (x,i))
  | .stream n init c, x =>
    let y := init.run x
    addCost (y.2 + 1) (streamRun (fun v => c.run (x,v)) n y.1)
  | .fold n init c, x =>
    addCost 1 (foldRun (fun i y => c.run (x,i,y)) (init.run x) (List.finRange n))
  | .unwind s init c, x =>
    let w := s.run x
    let y := init.run x
    addCost (w.2 + y.2 + 1) (unwindRun (fun u us v => c.run (x,u,us,v)) w.1 y.1)
  | .repeatUntil n init c, x =>
    let y := init.run x
    addCost (y.2 + 1) (loopRun (fun v => c.run (x,v)) n y.1)

  | .alarm fuel c, x =>
    let y := c.run x
    (if y.2 ≤ fuel then some y.1 else none, 5+3*min y.2 fuel)

/-- A compositional certificate. The bound is a theorem about `program.run`. -/
structure Build (K : Type) [Field K] [DecidableEq K] (f : X → Y) (bound : ℕ) where
  program : Cmd K X Y
  spec : ∀ x, (program.run x).1 = f x ∧ (program.run x).2 ≤ bound

end WLMI.Model
