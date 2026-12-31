import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Size

/-!
# Costed pseudocode

A wire has a type depending on the scalar field. A pair is a fixed bundle of
wires, an array is a handle. The shape of a program does not depend on its
field or data. The only scalar literals are zero and one. Index registers are
separate and cannot be reinterpreted as field elements.

`run` computes the value, the number of primitive operations, and the peak of
a user-specified scalar height in one recursion. Only the selected branch runs.
Static loops expand into their bodies, and array creation pays for one index
step and one store per slot.
-/

set_option autoImplicit false

namespace Rank2

structure Run (α : Type) where
  val : α
  work : ℕ
  peak : ℕ

namespace Run
variable {α β : Type}

def pure (a : α) : Run α := ⟨a, 0, 0⟩
def step (a : α) (work : ℕ := 1) (peak : ℕ := 0) : Run α := ⟨a, work, peak⟩

def bind (a : Run α) (f : α → Run β) : Run β :=
  let b := f a.val
  ⟨b.val, a.work + b.work, max a.peak b.peak⟩

def tab {ι : Type} [Fintype ι] (f : ι → Run α) : Run (ι → α) :=
  ⟨fun i => (f i).val, ∑ i, ((f i).work + 2), Finset.univ.sup fun i => (f i).peak⟩

@[simp] theorem bind_val (a : Run α) (f : α → Run β) :
    (a.bind f).val = (f a.val).val := rfl
@[simp] theorem bind_work (a : Run α) (f : α → Run β) :
    (a.bind f).work = a.work + (f a.val).work := rfl
@[simp] theorem bind_peak (a : Run α) (f : α → Run β) :
    (a.bind f).peak = max a.peak (f a.val).peak := rfl

/-- A joint postcondition on one execution. -/
def Meets (r : Run α) (a : α) (w h : ℕ) : Prop :=
  r.val = a ∧ r.work ≤ w ∧ r.peak ≤ h

theorem Meets.weaken {r : Run α} {a : α} {w h w' h' : ℕ} (hr : Meets r a w h)
    (hw : w ≤ w') (hh : h ≤ h') : Meets r a w' h' :=
  ⟨hr.1, hr.2.1.trans hw, hr.2.2.trans hh⟩

theorem Meets.bind {r : Run α} {a : α} {w h : ℕ}
    {f : α → Run β} {b : β} {w' h' : ℕ}
    (hr : Meets r a w h) (hs : Meets (f a) b w' h') :
    Meets (r.bind f) b (w + w') (max h h') := by
  unfold Meets
  rw [bind_val, bind_work, bind_peak, hr.1]
  exact ⟨hs.1, Nat.add_le_add hr.2.1 hs.2.1, max_le_max hr.2.2 hs.2.2⟩

theorem tab_meets {ι : Type} [Fintype ι] {f : ι → Run α} {a : ι → α} {w h : ℕ}
    (hf : ∀ i, Meets (f i) (a i) w h) :
    Meets (tab f) a (Fintype.card ι * (w + 2)) h := by
  refine ⟨funext fun i => (hf i).1, ?_, Finset.sup_le fun i _ => (hf i).2.2⟩
  change ∑ i, ((f i).work + 2) ≤ _
  calc
    _ ≤ ∑ _i : ι, (w + 2) := Finset.sum_le_sum fun i _ =>
      Nat.add_le_add_right (hf i).2.1 2
    _ = _ := by simp

end Run


inductive Wire : Type 1 where
  | field
  | fixed (ι : Type)
  | prod (A B : Wire)
  | table (ι : Type) (A : Wire)

@[reducible] def Wire.interp (A : Wire) (K : Type) : Type := match A with
  | .field => K
  | .fixed ι => ι
  | .prod B C => B.interp K × C.interp K
  | .table ι B => ι → B.interp K

instance : CoeFun Wire (fun _ => Type → Type) := ⟨Wire.interp⟩

abbrev Scalar : Wire := .field
abbrev Flag : Wire := .fixed Bool
abbrev Index : Wire := .fixed ℕ
abbrev UnitW : Wire := .fixed Unit
abbrev Both (A B : Wire) : Wire := .prod A B
abbrev Table (ι : Type) (A : Wire) : Wire := .table ι A
abbrev Addr (ι : Type) : Wire := .fixed ι

inductive Arith where
  | add | sub | mul | div

def Arith.eval {K : Type} [Field K] [DecidableEq K] : Arith → K → K → K
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => if b = 0 then 0 else a / b

def Arith.cost : Arith → ℕ
  | .div => 2
  | _ => 1

/-- Syntax of deterministic high-level programs. `keep` lets the body refer to
the original argument and to the newly computed value without recomputation. -/
inductive Code : Wire → Wire → Type 1 where
  | arg {A} : Code A A
  | fst {A B} : Code (Both A B) A
  | snd {A B} : Code (Both A B) B
  | seq {A B C} (p : Code A B) (q : Code B C) : Code A C
  | keep {A B C} (p : Code A B) (q : Code (Both A B) C) : Code A C
  | pair {A B C} (p : Code A B) (q : Code A C) : Code A (Both B C)
  | lit {A} (one : Bool) : Code A Scalar
  | op {A} (o : Arith) (a b : Code A Scalar) : Code A Scalar
  | isZero {A} (a : Code A Scalar) : Code A Flag
  | flag {A} (b : Bool) : Code A Flag
  | cond {A B} (test : Code A Flag) (p q : Code A B) : Code A B
  | number {A} (n : ℕ) : Code A Index
  | plus {A} (i j : Code A Index) : Code A Index
  | minus {A} (i j : Code A Index) : Code A Index
  | le {A} (i j : Code A Index) : Code A Flag
  | addr {A} {ι : Type} [Fintype ι] (i : ι) : Code A (Addr ι)
  | toNat {A} {n : ℕ} (i : Code A (Addr (Fin n))) : Code A Index
  | bounded {A} {n : ℕ} (i : Code A Index) (fallback : Fin n) : Code A (Addr (Fin n))
  | read {A B} {ι : Type} (v : Code A (Table ι B)) (i : Code A (Addr ι)) : Code A B
  | write {A B} {ι : Type} [DecidableEq ι] (v : Code A (Table ι B))
      (i : Code A (Addr ι)) (x : Code A B) : Code A (Table ι B)
  | tab {A B} {ι : Type} [Fintype ι] (body : ι → Code A B) : Code A (Table ι B)

namespace Code
variable {A B C : Wire}

def atIdx {ι : Type} [Fintype ι] (v : Code A (Table ι B)) (i : ι) : Code A B :=
  .read v (.addr i)

def add (a b : Code A Scalar) : Code A Scalar := .op .add a b
def sub (a b : Code A Scalar) : Code A Scalar := .op .sub a b
def mul (a b : Code A Scalar) : Code A Scalar := .op .mul a b
def divide (a b : Code A Scalar) : Code A Scalar := .op .div a b

variable {K : Type} [Field K] [DecidableEq K]

/-- A table of handles only reads or replaces one handle at a time. -/
def run (h : K → ℕ) : {A B : Wire} → Code A B → A K → Run (B K)
  | _, _, .arg, a => .pure a
  | _, _, .fst, a => .pure a.1
  | _, _, .snd, a => .pure a.2
  | _, _, .seq p q, a => (run h p a).bind fun b => run h q b
  | _, _, .keep p q, a => (run h p a).bind fun b => run h q (a,b)
  | _, _, .pair p q, a =>
      (run h p a).bind fun b => (run h q a).bind fun c => .pure (b,c)
  | _, _, .lit b, _ =>
      let x : K := if b then 1 else 0
      .step x 1 (h x)
  | _, _, .op o p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y =>
        let z := o.eval x y
        .step z o.cost (h z)
  | _, _, .isZero p, a =>
      (run h p a).bind fun x => .step (decide (x = 0))
  | _, _, .flag b, _ => .step b
  | _, _, .cond p q r, a =>
      (run h p a).bind fun b =>
        (Run.step ()).bind fun _ => if b then run h q a else run h r a
  | _, _, .number n, _ => .step n
  | _, _, .plus p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y => .step (x+y)
  | _, _, .minus p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y => .step (x-y)
  | _, _, .le p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y => .step (decide (x ≤ y))
  | _, _, @Code.addr _ _ _ i, _ => .step i
  | _, _, .toNat p, a => (run h p a).bind fun x => .step x.val
  | _, _, @Code.bounded _ n p z, a =>
      (run h p a).bind fun i => .step (if hi : i < n then ⟨i,hi⟩ else z) 2
  | _, _, .read p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun i => .step (x i)
  | _, _, @Code.write _ _ _ _ p q r, a =>
      (run h p a).bind fun x => (run h q a).bind fun i =>
        (run h r a).bind fun z => .step (Function.update x i z)
  | _, _, @Code.tab _ _ _ _ f, a => .tab fun i => run h (f i) a

end Code

/-- Length of a reduced rational using a sign and the larger binary length. -/
def bits (q : ℚ) : ℕ := 1 + max q.num.natAbs.size q.den.size

end Rank2

namespace Rank2.Code

variable {A B : Wire} {K : Type} [Field K] [DecidableEq K]

/-- Instrumentation is observational. In particular the height cannot alter
any comparison, test, or loop iteration. -/
theorem run_same (p : Code A B) (h g : K → ℕ) (x : A K) :
    (p.run h x).val = (p.run g x).val ∧
    (p.run h x).work = (p.run g x).work := by
  induction p <;> simp_all only [run, Run.pure, Run.bind, Run.step, Run.tab, and_self]
  all_goals split <;> simp_all only [and_self]

end Rank2.Code
