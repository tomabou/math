import FastLDMI.Micro.Scalar
import FastLDMI.MM.Core

/-!
# A time monad for structured recursion

The constructor is private. A reference is an already evaluated local
variable or a scalar literal. No array comprehensions are primitive.
Each iteration of tabulation pays for loop control and a write, as in
Micro.Code. Operations that manipulate lists charge for reading the
tag and fields or for allocating the cons pair. An in-place overwrite
consumes its old row. Callers pass only the new row to the continuation.
-/
open LDMI
namespace FastLDMI
structure Pulse (A : Type) where
  private mk ::
  val : A
  time : ℕ

namespace Pulse
open Scan.Machine.Code
variable {A B C V K : Type} {n m : ℕ}

def ref (x : A) : Pulse A := ⟨x,1⟩
def link (p : Pulse A) (g : A → Pulse B) : Pulse B :=
  let z := g p.val
  ⟨z.val,p.time + 1 + z.time⟩

instance : Bind Pulse := ⟨link⟩

/-- A dependent binding, useful when the domain of the following
loop is established by the result of a preceding traversal. -/
def verified {P : A → Prop} (p : Pulse A) (w : P p.val) (g : ∀ x, P x → Pulse B) : Pulse B :=
  let y := g p.val w
  ⟨y.val,p.time + 1 + y.time⟩

theorem verified_val {P : A → Prop} (p : Pulse A) (w : P p.val) (g : ∀ x, P x → Pulse B) :
    (verified p w g).val = (g p.val w).val := rfl
theorem verified_time {P : A → Prop} (p : Pulse A) (w : P p.val) (g : ∀ x, P x → Pulse B) :
    (verified p w g).time = p.time+1+(g p.val w).time := rfl


@[simp] theorem ref_val (x : A) : (ref x).val = x := rfl
@[simp] theorem ref_time (x : A) : (ref x).time = 1 := rfl
@[simp] theorem bind_val (p : Pulse A) (g : A → Pulse B) : (p >>= g).val = (g p.val).val := rfl
@[simp] theorem bind_time (p : Pulse A) (g : A → Pulse B) :
    (p >>= g).time = p.time + 1 + (g p.val).time := rfl

def join (x : A) (y : B) : Pulse (A × B) := ⟨(x,y),1+1+2⟩
def fst (x : A × B) : Pulse A := ⟨x.1,1+1⟩
def snd (x : A × B) : Pulse B := ⟨x.2,1+1⟩

def test (b : Bool) (l r : Unit → Pulse A) : Pulse A :=
  let z := if b then l () else r ()
  ⟨z.val,1+1+z.time⟩

theorem test_val (b : Bool) (l r : Unit → Pulse A) :
    (test b l r).val = if b then (l ()).val else (r ()).val := by cases b <;> rfl

theorem test_time (b : Bool) (l r : Unit → Pulse A) :
    (test b l r).time = 2 + if b then (l ()).time else (r ()).time := by cases b <;> rfl

def cases (o : Option A) (l : Unit → Pulse B) (r : A → Pulse B) : Pulse B :=
  let z := match o with
    | none => l ()
    | some x => r x
  ⟨z.val,1+1+1+z.time⟩

def view (o : A ⊕ B) (l : A → Pulse C) (r : B → Pulse C) : Pulse C :=
  let z := Sum.elim l r o
  ⟨z.val,1+1+1+z.time⟩

def cons (i : A) (l : List A) : Pulse (List A) := ⟨i::l,1+1+1+2⟩
def head (l : List A) : Pulse (Option A) := ⟨l.head?,1+1+1+1⟩
def inspect (l : List A) (nil : Unit → Pulse B) (step : A → List A → Pulse B) : Pulse B :=
  match l with
  | [] => let z := nil (); ⟨z.val,1+1+z.time⟩
  | i::is => let z := step i is; ⟨z.val,1+1+1+1+z.time⟩

def read (x : V → A) (i : V) : Pulse A := ⟨x i,1+1+1⟩
def bit [DecidableEq V] (x : Finset V) (i : V) : Pulse Bool := ⟨decide (i ∈ x),1+1+1⟩
def put [DecidableEq V] (x : V → A) (i : V) (a : A) :
    Pulse (V → A) := ⟨Function.update x i a,1+1+1+1⟩

def plus (x y : ℕ) : Pulse ℕ := ⟨x+y,1+1+1⟩
def minus (x y : ℕ) : Pulse ℕ := ⟨x-y,1+1+1+1+1⟩
def le (x y : ℕ) : Pulse Bool := ⟨decide (x ≤ y),1+1+1⟩
def lt (x y : ℕ) : Pulse Bool := ⟨decide (x < y),1+1+1⟩
def low (x y : ℕ) : Pulse ℕ := ⟨min x y,1+1+1+1+1⟩
def equal [DecidableEq V] (_ : Axis V) (x y : V) : Pulse Bool := ⟨decide (x = y),1+1+1⟩
def xor (x y : Bool) : Pulse Bool := ⟨decide (x ≠ y),1+1+1⟩

def intAdd (x y : ℤ) : Pulse ℤ := ⟨x+y,1+1+1⟩
def intSub (x y : ℤ) : Pulse ℤ := ⟨x-y,1+1+1⟩
def intNeg (x : ℤ) : Pulse ℤ := ⟨-x,1+1⟩
def intLE (x y : ℤ) : Pulse Bool := ⟨decide (x ≤ y),1+1+1⟩
def intLT (x y : ℤ) : Pulse Bool := ⟨decide (x < y),1+1+1⟩
def intEq (x y : ℤ) : Pulse Bool := ⟨decide (x = y),1+1+1⟩
def fadd [Field K] (x y : K) : Pulse K := ⟨x+y,1+1+1⟩
def fsub [Field K] (x y : K) : Pulse K := ⟨x-y,1+1+1⟩
def fmul [Field K] (x y : K) : Pulse K := ⟨x*y,1+1+1⟩
def fneg [Field K] (x : K) : Pulse K := ⟨-x,1+1⟩
def fzero [Field K] [DecidableEq K] (x : K) : Pulse Bool := ⟨decide (x = 0),1+1⟩
def finv [Field K] [DecidableEq K] (x : K) : Pulse K := do
  let z ← fzero x
  test z (fun _ => ref 0) (fun _ => ⟨x⁻¹,1+1⟩)

theorem finv_val [Field K] [DecidableEq K] (x : K) : (finv x).val = x⁻¹ := by
  simp [finv,fzero,test_val]; intro e; exact e.symm

theorem finv_le [Field K] [DecidableEq K] (x : K) : (finv x).time ≤ 7 := by
  simp only [finv,fzero,bind_time,test_time,ref_time]; split <;> decide

/-- Calls the already metered matrix interpreter. There is no time
argument supplied by the caller. -/
def invoke (p : MM.Result A) : Pulse A := ⟨p.value,1+p.cost⟩
@[simp] theorem invoke_val (p : MM.Result A) : (invoke p).val = p.value := rfl
@[simp] theorem invoke_time (p : MM.Result A) : (invoke p).time = 1+p.cost := rfl

def eval [Field K] [DecidableEq K] {f : A → B} (p : Micro.Code K n f)
    (x : A) : Pulse B := ⟨f x,1+p.time x⟩

theorem eval_le [Field K] [DecidableEq K] {f : A → B} (p : Micro.Code K n f)
    (x : A) : (eval p x).time ≤ 1+n := Nat.add_le_add_left (p.bounded x) _

def tab (d : Axis V) (p : V → Pulse A) : Pulse (V → A) :=
  ⟨fun i => (p i).val,4 + visits (fun i => (p i).time) d.indices⟩

def mask [DecidableEq V] (d : Axis V) (p : V → Pulse Bool) : Pulse (Finset V) :=
  ⟨d.bits (fun i => (p i).val),4 + visits (fun i => (p i).time) d.indices⟩

theorem tab_val (d : Axis V) (p : V → Pulse A) : (tab d p).val = fun i => (p i).val := rfl
theorem mask_val [DecidableEq V] (d : Axis V) (p : V → Pulse Bool) :
    (mask d p).val = d.bits fun i => (p i).val := rfl

theorem tab_le (d : Axis V) {p : V → Pulse A} (h : ∀ i, (p i).time ≤ n) :
    (tab d p).time ≤ 4 + d.len * (n+4) := Nat.add_le_add_left (visits_le _ h) _

theorem mask_le [DecidableEq V] (d : Axis V) {p : V → Pulse Bool} (h : ∀ i, (p i).time ≤ n) :
    (mask d p).time ≤ 4 + d.len * (n+4) := Nat.add_le_add_left (visits_le _ h) _

def roll (l : List V) (p : V → Pulse A) (x : B) (combine : A → B → Pulse B) : Pulse B :=
  match l with
  | [] => ⟨x,1+1+1⟩
  | i::is =>
    let u := p i
    let b := roll is p x combine
    let y := combine u.val b.val
    ⟨y.val,1+1+1+1+u.time+1+b.time+1+y.time⟩

theorem roll_val (l : List V) (p : V → Pulse A) (x : B) (combine : A → B → Pulse B) :
    (roll l p x combine).val =
      l.foldr (fun i b => (combine (p i).val b).val) x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [roll,ih]

theorem roll_le (l : List V) {p : V → Pulse A} (x : B) (combine : A → B → Pulse B)
    (h : ∀ i, (p i).time ≤ n) (g : ∀ a b, (combine a b).time ≤ m) :
    (roll l p x combine).time ≤ 3 + l.length*(n+m+6) := by
  induction l with
  | nil => simp [roll]
  | cons i l ih =>
    rw [roll,List.length_cons,Nat.succ_mul]
    have := h i; have := g (p i).val (roll l p x combine).val
    dsimp only; omega

/-- Copying a list to consecutive array slots starting at the first
slot. The offset is an index, not a recomputed list length. The empty
case records the length and the cons case writes a reference. -/
def vector : (l : List A) → Pulse (Fin l.length → A)
  | [] => ⟨Fin.elim0,1+1+1+1⟩
  | i::is => let v := vector is; ⟨Fin.cons i v.val,1+1+1+1+1+1+1+v.time⟩

theorem vector_val (l : List A) : (vector l).val = l.get := by
  induction l with
  | nil => exact funext fun i => Fin.elim0 i
  | cons i l ih =>
    rw [vector]
    dsimp only
    rw [ih]
    ext j; cases j using Fin.cases <;> rfl

theorem vector_time (l : List A) : (vector l).time = 4+l.length*7 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [vector,ih,List.length_cons]; omega

end Pulse
end FastLDMI
