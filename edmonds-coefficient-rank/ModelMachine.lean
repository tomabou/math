import ModelCarrier
import SCHeight

/-!
# A closed language for arithmetic and comparison programs

`Code K X Y` has input type X, output type Y and primitive field K. Products
of handles and options are used for local variables and control flow.
Arrays are immutable with random access. Every tabulation runs its body
once at each address and pays for the counter, loop control and a write.
A scan evaluates the predicates in index order, retaining the first success.
A reduction executes an initial program and one body and combining program
per address. There is no instruction for embedding a function X → Y.

`Outcome` is a mathematical execution record. Its last field instruments
every scalar arithmetic operand and result. No instruction reads the
instrumentation. The interpreter uses structural recursion on programs
and bounded iteration on lists or natural numbers.
-/
noncomputable section
set_option autoImplicit false
namespace BoundedRank
open scoped Classical

instance {F X ι κ : Type} [Carrier F X] : Carrier F (Matrix ι κ X) where
  store R := Matrix ι κ (Carrier.Box F X R)
  gauge g := .mat (Carrier.measure F X g)
  relate r x y := ∀ i j, Carrier.rel r (x i j) (y i j)

/-- A field with no extra scalar instrumentation, used for primitive
arithmetic in the general-field theorem. -/
def trivialHeight (K : Type) [Field K] : Height K where
  ht _ := 0
  ht_zero := rfl
  ht_one := rfl
  ht_neg _ := rfl
  ht_inv _ := le_rfl
  ht_add _ _ := Nat.zero_le _
  ht_mul _ _ := le_rfl
  ht_det _ := Nat.zero_le _

structure Outcome (Y : Type) where
  value : Y
  steps : ℕ
  peak : ℕ

namespace Outcome
variable {X Y Z ι : Type}

def tick (x : X) : Outcome X := ⟨x,1,0⟩

def follow (u : Outcome X) (v : Outcome Y) : Outcome Y :=
  ⟨v.value,u.steps+v.steps,max u.peak v.peak⟩

def pay (u : Outcome X) (n : ℕ) : Outcome X := ⟨u.value,u.steps+n,u.peak⟩

def loop (init : Outcome Y) (step : Y → Outcome Y) : ℕ → Outcome Y
  | 0 => init.pay 1
  | i+1 =>
    let prev := loop init step i
    (prev.follow (step prev.value)).pay 2

def fold (init : Outcome Y) (body : ι → Outcome Y) (join : Y × Y → Outcome Y)
    (width : ℕ) : List ι → Outcome Y
  | [] => init
  | i :: is =>
    let a := body i
    let b := fold init body join width is
    ((a.follow b).follow (join (a.value,b.value))).pay (width+2)

variable [Fintype ι] [Index ι]

/-- An indexed family here is the table of completed executions. The
numerical cost and the returned values use the same family. -/
def table (body : ι → Outcome Y) : Outcome (ι → Y) :=
  ⟨fun i => (body i).value,
   1 + ∑ i, ((body i).steps + Index.width ι + 2),
   Finset.univ.sup fun i => (body i).peak⟩

def matrix {κ : Type} [Fintype κ] [Index κ] (body : ι × κ → Outcome Y) :
    Outcome (Matrix ι κ Y) :=
  let t := table body
  ⟨Matrix.of fun i j => t.value (i,j), t.steps, t.peak⟩

/-- Evaluate the head, evaluate the suffix, test the option tag, and
retain the first success. The empty list initializes the accumulator. -/
def seek (body : ι → Outcome (Option Y)) (w : ℕ) : List ι → Outcome (Option Y)
  | [] => tick none
  | i :: l =>
    let a := body i
    let b := seek body w l
    let z := match a.value with
      | none => b.value
      | some y => some y
    ⟨z,a.steps+b.steps+w+2,max a.peak b.peak⟩

def scan (body : ι → Outcome (Option Y)) : Outcome (Option Y) :=
  seek body (Index.width ι) (Index.enum ι)

end Outcome

/-- Each comparison descends through a statically typed address. -/
def Layout.compare : {ι : Type} → Layout ι → ι → ι → Outcome Bool
  | _, .fin _, i, j => .tick (decide (i = j))
  | _, .prod l r, i, j =>
    let a := l.compare i.1 j.1
    let b := r.compare i.2 j.2
    ⟨a.value && b.value,a.steps+b.steps+1,0⟩
  | _, .opt l, some i, some j => (l.compare i j).pay 1
  | _, .opt _, none, none => .tick true
  | _, .opt _, none, some _ => .tick false
  | _, .opt _, some _, none => .tick false

theorem Layout.compare_ok {ι : Type} (l : Layout ι) (i j : ι) :
    ((l.compare i j).value = true ↔ i = j) ∧
    (l.compare i j).steps ≤ l.width ∧ (l.compare i j).peak = 0 := by
  induction l with
  | fin => simp [Layout.compare,Layout.width,Outcome.tick]
  | prod l r hl hr =>
    refine ⟨?_,Nat.succ_le_succ (Nat.add_le_add (hl i.1 j.1).2.1 (hr i.2 j.2).2.1),rfl⟩
    simp only [Layout.compare,Bool.and_eq_true,(hl _ _).1,(hr _ _).1,Prod.ext_iff]
  | opt l hl =>
    cases i <;> cases j <;> simp [Layout.compare,Layout.width,Outcome.tick,Outcome.pay,
      (hl _ _).1,(hl _ _).2.1,(hl _ _).2.2]

inductive BinOp | add | sub | mul | div
inductive UnOp | neg | inv
inductive NumOp | plus | minus
inductive CmpOp | lt | eqN

def BinOp.apply {K : Type} [Field K] : BinOp → K → K → K
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def UnOp.apply {K : Type} [Field K] : UnOp → K → K
  | .neg => Neg.neg
  | .inv => Inv.inv

def NumOp.apply : NumOp → ℕ → ℕ → ℕ
  | .plus => (· + ·)
  | .minus => (· - ·)

def CmpOp.apply : CmpOp → ℕ → ℕ → Bool
  | .lt => fun x y => decide (x < y)
  | .eqN => fun x y => decide (x = y)

/-- Syntax of well-typed pseudocode. No unchecked return, cost annotation,
field-valued literal, matrix operation or arbitrary comparison is an opcode. -/
inductive Code (K : Type) : Type → Type → Type 1 where
  | arg {X : Type} : Code K X X
  | fst {X Y : Type} : Code K (X × Y) X
  | snd {X Y : Type} : Code K (X × Y) Y
  | absent {X Y : Type} : Code K X (Option Y)
  | present {Y : Type} : Code K Y (Option Y)
  | bit {X : Type} (b : Bool) : Code K X Bool
  | literal {X : Type} (n : ℕ) : Code K X ℕ
  | index {X : Type} {n : ℕ} (i : Fin n) : Code K X (Fin n)
  | val {n : ℕ} : Code K (Fin n) ℕ
  | num (op : NumOp) : Code K (ℕ × ℕ) ℕ
  | cmp (op : CmpOp) : Code K (ℕ × ℕ) Bool
  | eqIndex {ι : Type} [Index ι] : Code K (ι × ι) Bool
  | read {ι Y : Type} [Index ι] : Code K ((ι → Y) × ι) Y
  | getM {ι κ Y : Type} [Index ι] [Index κ] :
      Code K (Matrix ι κ Y × ι × κ) Y
  | zero : Code K Unit K
  | one : Code K Unit K
  | unary (op : UnOp) : Code K K K
  | binary (op : BinOp) : Code K (K × K) K
  | isZero : Code K K Bool
  | closed {X Y : Type} : Code K Unit Y → Code K X Y
  | seq {X Y Z : Type} : Code K X Y → Code K Y Z → Code K X Z
  | two {X Y Z W : Type} : Code K X Y → Code K X Z → Code K (Y × Z) W → Code K X W
  | three {X Y Z W V : Type} :
      Code K X Y → Code K X Z → Code K X W → Code K (Y × Z × W) V → Code K X V
  | branch {X Y : Type} : Code K X Bool → Code K X Y → Code K X Y → Code K X Y
  | optCase {X Y Z : Type} :
      Code K X (Option Y) → Code K X Z → Code K (X × Y) Z → Code K X Z
  | tab {X Y ι : Type} [Fintype ι] [Index ι] :
      Code K (X × ι) Y → Code K X (ι → Y)
  | mat {X Y ι κ : Type} [Fintype ι] [Fintype κ] [Index ι] [Index κ] :
      Code K (X × ι × κ) Y → Code K X (Matrix ι κ Y)
  | scan {X Y ι : Type} [Fintype ι] [Index ι] :
      Code K (X × ι) (Option Y) → Code K X (Option Y)
  | fold {X Y ι : Type} [Index ι] :
      Code K Unit Y → Code K (X × ι) Y → Code K (Y × Y) Y → Code K X Y
  | loop {X Y : Type} (n : ℕ) : Code K X Y → Code K (X × Y) Y → Code K X Y

namespace Code
variable {K X Y : Type} [Field K] [Height K]

/-- Evaluation is total. Products of subresults passed to a command are
its arguments. Explicit pair construction uses the `arg` instruction.
Static natural literals cost their unary construction. -/
def run : {X Y : Type} → Code K X Y → X → Outcome Y
  | _, _, .arg, x => .tick x
  | _, _, .fst, x => .tick x.1
  | _, _, .snd, x => .tick x.2
  | _, _, .absent, _ => .tick none
  | _, _, .present, x => .tick (some x)
  | _, _, .bit b, _ => .tick b
  | _, _, .literal n, _ => ⟨n,n+1,0⟩
  | _, _, .index (n := n) i, _ => ⟨i,n+1,0⟩
  | _, _, .val, i => .tick i.val
  | _, _, .num op, p => .tick (op.apply p.1 p.2)
  | _, _, .cmp op, p => .tick (op.apply p.1 p.2)
  | _, _, @Code.eqIndex _ ι _ix, p => (Layout.compare Index.layout p.1 p.2).pay 1
  | _, _, @Code.read _ _ _ _, p => .tick (p.1 p.2)
  | _, _, @Code.getM _ _ _ _ _ _, p => .tick (p.1 p.2.1 p.2.2)
  | _, _, .zero, _ => .tick 0
  | _, _, .one, _ => .tick 1
  | _, _, .unary op, x =>
    let y := op.apply x
    ⟨y,1,max (ht x) (ht y)⟩
  | _, _, .binary op, p =>
    let y := op.apply p.1 p.2
    ⟨y,1,max (max (ht p.1) (ht p.2)) (ht y)⟩
  | _, _, .isZero, x => ⟨decide (x = 0),1,ht x⟩
  | _, _, .closed p, _ => run p ()
  | _, _, .seq p q, x =>
    let a := run p x
    a.follow (run q a.value)
  | _, _, .two p q r, x =>
    let a := run p x
    let b := run q x
    (a.follow b).follow (run r (a.value,b.value))
  | _, _, .three p q r s, x =>
    let a := run p x
    let b := run q x
    let c := run r x
    ((a.follow b).follow c).follow (run s (a.value,b.value,c.value))
  | _, _, .branch p q r, x =>
    let a := run p x
    (a.follow (if a.value then run q x else run r x)).pay 1
  | _, _, .optCase p q r, x =>
    let a := run p x
    (a.follow (a.value.elim (run q x) (fun y => run r (x,y)))).pay 1
  | _, _, @Code.tab _ _ _ _ _ft _ix body, x => Outcome.table (fun i => run body (x,i))
  | _, _, @Code.mat _ _ _ _ _ _ft _gt _ix _iy body, x => Outcome.matrix (fun i => run body (x,i))
  | _, _, @Code.scan _ _ _ _ _ft _ix body, x => Outcome.scan (fun i => run body (x,i))
  | _, _, @Code.fold _ _ _ ι _ix p q r, x =>
    Outcome.fold (run p ()) (fun i => run q (x,i)) (run r) (Index.width ι) (Index.enum ι)
  | _, _, .loop n p q, x => Outcome.loop (run p x) (fun y => run q (x,y)) n

end Code
end BoundedRank
