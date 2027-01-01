module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
Arithmetic decision programs. A source denotes *one* input cell, a previously
computed scalar, or 0 or 1. A node cannot inspect a scalar in any other way.
The access pattern is statically unrolled along each branch. A copy, two
arithmetic operands and a destination are never vector operations.

The second half of this file is a proof system for constructing programs.
A signal X → F denotes a scalar on all possible inputs at once. In particular
having an arbitrary mathematical function X → F does not make it readable.
-/
@[expose] public section

namespace Delta
noncomputable section

inductive Source (ι : Type*) where
  | input (i : ι)
  | slot (i : ℕ)
  | zero
  | one

inductive Op where
  | copy
  | add
  | sub
  | mul
  | div

inductive Code (ι Y : Type*) where
  | stop (y : Y)
  | calc (o : Op) (a b : Source ι) (k : Code ι Y)
  | test (a : Source ι) (yes no : Code ι Y)

structure Timed (Y : Type*) where
  value : Y
  cost : ℕ

/-- The interpreter uses only a static return, a single primitive, and
sequential composition. There is no price annotation in the syntax. -/
def Timed.ret {Y : Type*} (y : Y) : Timed Y := ⟨y,0⟩
def Timed.tick {Y : Type*} (y : Y) : Timed Y := ⟨y,1⟩

/-- Sequential composition. -/
def Timed.bind {X Y : Type*} (t : Timed X) (k : X → Timed Y) : Timed Y :=
  let u := k t.value
  ⟨u.value, t.cost + u.cost⟩

variable {F X Y ι : Type*} [Field F]

def Source.get (r : ι → F) (s : ℕ → F) : Source ι → F
  | .input i => r i
  | .slot i => s i
  | .zero => 0
  | .one => 1

def Op.act (o : Op) (a b : F) : F :=
  match o with
  | .copy => a
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b

def Source.fetch (r : ι → F) (s : ℕ → F) (a : Source ι) : Timed F :=
  Timed.tick (a.get r s)

def Source.check [DecidableEq F] (r : ι → F) (s : ℕ → F) (a : Source ι) : Timed Bool :=
  (a.fetch r s).bind fun x => Timed.tick (decide (x = 0))

theorem Source.check_eq [DecidableEq F] (r : ι → F) (s : ℕ → F) (a : Source ι) :
    a.check r s = ⟨decide (a.get r s = 0),2⟩ := rfl

/-- Only an actual operand is read. The last tick writes the new cell.
On the zero branch of division there is no divide operation. -/
def Op.step [DecidableEq F] (o : Op) (r : ι → F) (s : ℕ → F)
    (a b : Source ι) : Timed F :=
  (a.fetch r s).bind fun x =>
    match o with
    | .copy => Timed.tick x
    | .add => (b.fetch r s).bind fun y => (Timed.tick (x+y)).bind Timed.tick
    | .sub => (b.fetch r s).bind fun y => (Timed.tick (x-y)).bind Timed.tick
    | .mul => (b.fetch r s).bind fun y => (Timed.tick (x*y)).bind Timed.tick
    | .div => (b.fetch r s).bind fun y =>
        (Timed.tick (decide (y = 0))).bind fun z =>
          if z then Timed.tick 0 else (Timed.tick (x/y)).bind Timed.tick

theorem Op.step_spec [DecidableEq F] (o : Op) (r : ι → F) (s : ℕ → F)
    (a b : Source ι) :
    (o.step r s a b).value = o.act (a.get r s) (b.get r s) ∧
    0 < (o.step r s a b).cost ∧ (o.step r s a b).cost ≤ 5 := by
  cases o <;> by_cases h : b.get r s = 0 <;>
    simp [Op.step,Op.act,Source.fetch,Timed.tick,Timed.bind,h]

/-- Fresh destinations are addressed by distance from the last value.
The representation here is an extensional store, accessed one cell at a time. -/
def pushed (s : ℕ → F) (v : F) : ℕ → F
  | 0 => v
  | i+1 => s i

/-- Interpreter shared by discrete answers (Code.exec) and square products
(SquareProgram.execute). The terminal operation is fixed by the output
format. Neither interface lets programs supply a terminal function.
A test costs one read and one zero comparison. -/
def Code.evalWith {Z : Type*} [DecidableEq F]
    (leaf : Y → (ι → F) → (ℕ → F) → Timed Z)
    (r : ι → F) (s : ℕ → F) : Code ι Y → Timed Z
  | .stop y => leaf y r s
  | .calc o a b k =>
      (o.step r s a b).bind fun v => k.evalWith leaf r (pushed s v)
  | .test a yes no =>
      (a.check r s).bind fun z =>
        if z then yes.evalWith leaf r s else no.evalWith leaf r s

def Code.exec [DecidableEq F] (r : ι → F) (s : ℕ → F) (c : Code ι Y) : Timed Y :=
  c.evalWith (fun y _ _ => Timed.ret y) r s

def Code.run [DecidableEq F] (p : Code ι Y) (r : ι → F) := p.exec r (fun _ => 0)

/-- Context of an unrolled branch. X ranges over complete inputs.
The live predicate records which inputs can reach the branch. -/
structure View (X F : Type*) where
  live : X → Prop
  data : (X → F) → Prop

namespace View
variable (Γ Δ Θ : View X F)

def Has (x : X → F) : Prop :=
  ∃ y, (y = 0 ∨ y = 1 ∨ Γ.data y) ∧ ∀ w, Γ.live w → y w = x w

def Extends : Prop := (∀ w, Δ.live w → Γ.live w) ∧ ∀ x, Γ.Has x → Δ.Has x

instance : Preorder (View X F) where
  le := Extends
  le_refl _ := ⟨fun _ => id, fun _ => id⟩
  le_trans _ _ _ h g := ⟨fun w hw => h.1 w (g.1 w hw), fun x hx => g.2 x (h.2 x hx)⟩

def push (x : X → F) : View X F := ⟨Γ.live, fun y => y = x ∨ Γ.data y⟩
def cut (p : X → Prop) : View X F := ⟨fun w => Γ.live w ∧ p w, Γ.data⟩
def block {ι : Type*} (x : ι → X → F) : View X F :=
  ⟨Γ.live, fun y => (∃ i, x i = y) ∨ Γ.data y⟩

theorem zero : Γ.Has 0 := ⟨0, Or.inl rfl, by simp⟩
theorem one : Γ.Has 1 := ⟨1, Or.inr (Or.inl rfl), by simp⟩
theorem read {x : X → F} (h : Γ.data x) : Γ.Has x := ⟨x, .inr (.inr h), by simp⟩

variable {Γ Δ Θ}
theorem Has.mono {x : X → F} (hx : Γ.Has x) (h : Γ ≤ Δ) : Δ.Has x := h.2 _ hx
theorem Has.congr {x y : X → F} (hx : Γ.Has x)
    (h : ∀ w, Γ.live w → x w = y w) : Γ.Has y := by
  obtain ⟨z, hz, hh⟩ := hx
  exact ⟨z, hz, fun w hw => (hh w hw).trans (h w hw)⟩

theorem extends_of (hl : ∀ w, Δ.live w → Γ.live w)
    (hh : ∀ x, Γ.data x → Δ.Has x) : Γ ≤ Δ := by
  refine ⟨hl, ?_⟩
  rintro x ⟨y, rfl|rfl|h, he⟩
  · exact Δ.zero.congr fun w hw => he w (hl w hw)
  · exact Δ.one.congr fun w hw => he w (hl w hw)
  · exact (hh _ h).congr fun w hw => he w (hl w hw)

theorem le_push (Γ : View X F) (x) : Γ ≤ Γ.push x :=
  extends_of (fun _ => id) (fun _ h => read _ (.inr h))
theorem le_cut (Γ : View X F) (p) : Γ ≤ Γ.cut p :=
  extends_of (fun _ h => h.1) (fun _ h => read _ h)
theorem le_block (Γ : View X F) {ι : Type*} (x : ι → X → F) : Γ ≤ Γ.block x :=
  extends_of (fun _ => id) (fun _ h => read _ (.inr h))

theorem pushed_has (Γ : View X F) (x) : (Γ.push x).Has x := read _ (.inl rfl)
theorem block_has (Γ : View X F) {ι : Type*} (x : ι → X → F) (i : ι) :
    (Γ.block x).Has (x i) := read _ (.inl ⟨_, rfl⟩)

theorem push_le {x} (h : Γ ≤ Δ) (hx : Δ.Has x) : Γ.push x ≤ Δ :=
  extends_of h.1 fun _ he => he.elim (fun e => e.symm ▸ hx) (fun p => (Γ.read p).mono h)
theorem cut_le {p} (h : Γ ≤ Δ) (hp : ∀ w, Δ.live w → p w) : Γ.cut p ≤ Δ :=
  extends_of (fun w hw => ⟨h.1 _ hw, hp w hw⟩) fun _ he => (Γ.read he).mono h
theorem block_le {ι : Type*} {x : ι → X → F} (h : Γ ≤ Δ) (hx : ∀ i, Δ.Has (x i)) :
    Γ.block x ≤ Δ := by
  refine extends_of h.1 ?_
  rintro a (⟨i, rfl⟩|he)
  · exact hx i
  · exact (Γ.read he).mono h

def Mat {m n : Type*} (Γ : View X F) (A : X → Matrix m n F) :=
  ∀ i j, Γ.Has fun w => A w i j

theorem Mat.mono {m n : Type*} {A : X → Matrix m n F} (hm : Γ.Mat A) (h : Γ ≤ Δ) :
    Δ.Mat A := fun i j => (hm i j).mono h

end View

/-- A provisional price for the square product subroutine. Raw programs
have limit zero. Such a subroutine must be eliminated before extraction. -/
structure Rate where
  limit : ℕ
  price : ℕ
  pos : 0 < price

def raw : Rate := ⟨0,1,by decide⟩

def cells {m n : Type*} (A : X → Matrix m n F) (p : m × n) (w : X) := A w p.1 p.2

/-- A certificate of a decision program of depth at most k reaching P.
Only an explicitly bounded square product is abstracted, with a required
positive dimension. See Plan.realize for the elimination of all rules. -/
inductive Plan (r : Rate) : View X F → ℕ → (View X F → Prop) → Prop where
  | done {Γ P} (h : P Γ) : Plan r Γ 0 P
  | op {Γ : View X F} {P n a b} (o : Op) (ha : Γ.Has a) (hb : Γ.Has b)
      (k : Plan r (Γ.push fun w => o.act (a w) (b w)) n P) : Plan r Γ (1+n) P
  | test {Γ : View X F} {P n a} (ha : Γ.Has a)
      (yes : Plan r (Γ.cut fun w => a w = 0) n P)
      (no : Plan r (Γ.cut fun w => a w ≠ 0) n P) : Plan r Γ (1+n) P
  | square {Γ : View X F} {P n b} (hb : 0 < b) (hl : b ≤ r.limit)
      {A B : X → Matrix (Fin b) (Fin b) F} (ha : Γ.Mat A) (hc : Γ.Mat B)
      (k : Plan r (Γ.block (cells fun w => A w * B w)) n P) :
      Plan r Γ (r.price*b*b+n) P
  | weaken {Γ P n m} (t : Plan r Γ n P) (h : n ≤ m) : Plan r Γ m P

end
end Delta
