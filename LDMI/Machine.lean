import LDMI.Dimensions
import LDMI.Records

/-!
Unit-cost arithmetic and comparison programs.

An index of `Code` is the value function of the program. There is no constructor
for an arbitrary function or an arbitrary cost. The two scalar sorts are separate.
The operational reading of a product is a pair of words or references. Arrays are
immutable and tabulation writes one entry per iteration. A loop carries a single
state. All temporary cells become available for reuse once unreachable.
-/
namespace LDMI

structure Ops (K W : Type) where
  zero : K
  one : K
  add : K → K → K
  sub : K → K → K
  mul : K → K → K
  isZero : K → Bool
  inv : K → K
  nil : W
  plus : W → W → W
  minus : W → W → W
  half : W → W
  le : W → W → Bool

variable {K W : Type}

/-- Only finite input index sorts can be enumerated by a scan. A sum is a tagged scalar index. Its two ranges are scanned in order. -/
inductive Axis : Type → Type 1 where
  | fin (n : Nat) (expr : Coefficients) : Axis (Fin n)
  | sum {I J : Type} : Axis I → Axis J → Axis (I ⊕ J)

def Axis.indices {I : Type} (d : Axis I) : List I :=
  match d with
  | .fin n _ => List.finRange n
  | .sum a b => a.indices.map Sum.inl ++ b.indices.map Sum.inr

def Axis.len {I : Type} (d : Axis I) := d.indices.length

/-- Every segment of a tagged range has its own affine size expression. -/
def Axis.fits {I : Type} (s : Dimensions) (d : Axis I) : Prop :=
  match d with
  | .fin n e => e.eval s = n
  | .sum a b => a.fits s ∧ b.fits s

/-- In each loop the bound expression has the cardinality of the
enumeration. Its three scalar parameters will be the input dimensions. -/
structure LoopBound {I : Type} (d : Axis I) where
  params : Dimensions
  size : Extent params d.len
  segments : d.fits params

theorem Axis.contains {I} (d : Axis I) (i : I) : i ∈ d.indices := by
  induction d with
  | fin n _ => simp [indices]
  | sum a b ha hb => cases i <;> simp [indices, ha, hb]

/-- The extensional interpretation of a stored bit vector. This definition
only specifies the set denoted by the bits, as proved by `mem_bits`. -/
def Axis.bits {I} [DecidableEq I] (d : Axis I) (v : I → Bool) : Finset I :=
  (d.indices.filter v).toFinset

@[simp] theorem Axis.mem_bits {I} [DecidableEq I] (d : Axis I) (v : I → Bool) (i : I) :
    i ∈ d.bits v ↔ v i = true := by
  simp [bits, d.contains]

/-- Physical slots for a set, one bit per scalar index. -/
def Axis.encode {I} [DecidableEq I] (_ : Axis I) (s : Finset I) (i : I) : Bool := decide (i ∈ s)

@[simp] theorem Axis.encode_bits {I} [DecidableEq I] (d : Axis I) (v : I → Bool) :
    d.encode (d.bits v) = v := by
  funext i
  simp [encode]

@[simp] theorem Axis.bits_encode {I} [DecidableEq I] (d : Axis I) (s : Finset I) :
    d.bits (d.encode s) = s := by
  ext i
  simp [encode]

/-- A bound on the number of words reachable from a retained value. The tags
and array slots themselves are counted, including slots storing references. -/
inductive Layout (K W : Type) : Type → Type 1 where
  | field : Layout K W K
  | weight : Layout K W W
  | index : Layout K W Nat
  | bit : Layout K W Bool
  | idx {I : Type} : Axis I → Layout K W I
  | record {A B : Type} : Tag A B → Layout K W A → Layout K W B
  | pair {A B} : Layout K W A → Layout K W B → Layout K W (A × B)
  | sum {A B} : Layout K W A → Layout K W B → Layout K W (A ⊕ B)
  | opt {A} : Layout K W A → Layout K W (Option A)
  | mask {I} : Axis I → Layout K W (Finset I)
  | arr {I A} : Axis I → Layout K W A → Layout K W (I → A)

def Layout.words {A} (s : Layout K W A) : Nat :=
  match s with
  | .field | .weight | .index | .bit | .idx _ => 1
  | .record _ r => r.words
  | .pair a b => 2 + a.words + b.words
  | .sum a b => 2 + max a.words b.words
  | .opt a => 2 + a.words
  | .mask d => 1 + d.len
  | .arr d a => 1 + d.len * (1 + a.words)

variable {A B C I : Type} {o : Ops K W}

/-- Single-word instructions. The guarded reciprocal is defined separately.
There is no test for equality of two arbitrary values. -/
inductive Atom (o : Ops K W) : {A B : Type} → (A → B) → Type 1 where
  | fzero {A : Type} : Atom o (fun _ : A => o.zero)
  | fone {A : Type} : Atom o (fun _ : A => o.one)
  | add : Atom o (fun x : K × K => o.add x.1 x.2)
  | sub : Atom o (fun x : K × K => o.sub x.1 x.2)
  | mul : Atom o (fun x : K × K => o.mul x.1 x.2)
  | isZero : Atom o o.isZero
  | wzero {A : Type} : Atom o (fun _ : A => o.nil)
  | plus : Atom o (fun x : W × W => o.plus x.1 x.2)
  | minus : Atom o (fun x : W × W => o.minus x.1 x.2)
  | half : Atom o o.half
  | le : Atom o (fun x : W × W => o.le x.1 x.2)
  | lit {A : Type} (b : Bool) : Atom o (fun _ : A => b)
  | izero {A : Type} : Atom o (fun _ : A => (0 : Nat))
  | next : Atom o Nat.succ
  | prev : Atom o Nat.pred
  | ilt : Atom o (fun x : Nat × Nat => decide (x.1 < x.2))
  | ieq : Atom o (fun x : Nat × Nat => decide (x.1 = x.2))
  | imod2 : Atom o (fun x : Nat => x % 2)
  | first {A : Type} (n : Nat) : Atom o (fun _ : A => (0 : Fin (n+1)))
  | val {n : Nat} : Atom o (@Fin.val n)
  | eqIdx {I : Type} [DecidableEq I] (d : Axis I) :
      Atom o (fun x : I × I => decide (x.1 = x.2))
  | member {I : Type} [DecidableEq I] (d : Axis I) :
      Atom o (fun x : Finset I × I => d.encode x.1 x.2)
  | view {I : Type} [DecidableEq I] (d : Axis I) : Atom o d.bits
  | pack {A B : Type} (t : Tag A B) : Atom o t.pack
  | unpack {A B : Type} (t : Tag A B) : Atom o t.unpack
  | pairL {A B : Type} : Atom o (@Prod.fst A B)
  | pairR {A B : Type} : Atom o (@Prod.snd A B)
  | left {A B : Type} : Atom o (@Sum.inl A B)
  | right {A B : Type} : Atom o (@Sum.inr A B)
  | no {A B : Type} : Atom o (fun _ : A => (none : Option B))
  | yes {A : Type} : Atom o (@some A)
  | skip {A : Type} : Atom o (@id A)
  | read {I A : Type} (d : Axis I) : Atom o (fun x : (I → A) × I => x.1 x.2)

/-- A variable of arbitrary type can be copied as a reference. Loop bodies
receive an environment, the accumulator and the current scan index. -/
inductive Code (o : Ops K W) : {A B : Type} → (A → B) → Type 1 where
  | atom {A B} {f : A → B} : Atom o f → Code o f
  | reciprocal : Code o (fun x => if o.isZero x then o.zero else o.inv x)
  | pair {A B C} {f : A → B} {g : A → C} :
      Code o f → Code o g → Code o (fun x => (f x, g x))
  | seq {A B C} {f : A → B} {g : B → C} :
      Code o f → Code o g → Code o (fun x => g (f x))
  | cond {A B} {t : A → Bool} {f g : A → B} :
      Code o t → Code o f → Code o g → Code o (fun x => if t x then f x else g x)
  | casesOpt {A B C} {t : A → Option C} {f : A → B} {g : A × C → B} :
      Code o t → Code o f → Code o g →
      Code o (fun x => (t x).elim (f x) fun y => g (x, y))
  | casesSum {A B C D} {t : A → C ⊕ D} {f : A × C → B} {g : A × D → B} :
      Code o t → Code o f → Code o g →
      Code o (fun x => (t x).elim (fun y => f (x,y)) (fun z => g (x,z)))
  | tab {A B I} (d : Axis I) (limit : LoopBound d) {f : A × I → B} :
      Code o f → Code o (fun x i => f (x, i))
  | scan {A B I} (d : Axis I) (limit : LoopBound d) (s : Layout K W B) {f : A → B} {g : A × B × I → B} :
      Code o f → Code o g →
      Code o (fun x => d.indices.foldl (fun y i => g (x,y,i)) (f x))

namespace Code

/-- Count the control tree, including *both* branches. The body of each
loop occurs once, independently of the number of iterations. -/
def nodes {A B : Type} {f : A → B} (p : Code o f) : ℕ :=
  match p with
  | .atom _ | .reciprocal => 1
  | .pair u v | .seq u v | .scan _ _ _ u v => u.nodes + v.nodes + 1
  | .cond c u v | .casesOpt c u v | .casesSum c u v => c.nodes + u.nodes + v.nodes + 1
  | .tab _ _ u => u.nodes + 1

/-- Every loop is a scalar scan over at most L entries, and every
bound expression uses the very same dimensions D. -/
def short {A B : Type} {f : A → B} (p : Code o f) (D : Dimensions) (L : ℕ) : Prop :=
  match p with
  | .atom _ | .reciprocal => True
  | .pair u v | .seq u v => u.short D L ∧ v.short D L
  | .cond c u v | .casesOpt c u v | .casesSum c u v => c.short D L ∧ u.short D L ∧ v.short D L
  | .tab d k u => k.params = D ∧ d.len ≤ L ∧ u.short D L
  | .scan d k _ u v => k.params = D ∧ d.len ≤ L ∧ u.short D L ∧ v.short D L

def bound {A B : Type} {f : A → B} (p : Code o f) : Nat :=
  match p with
  | .atom _ => 1
  | .reciprocal => 3
  | .pair u v => u.bound + v.bound + 2
  | .seq u v => u.bound + v.bound + 1
  | .cond c u v => c.bound + 1 + max u.bound v.bound
  | .casesOpt c u v => c.bound + 2 + max u.bound v.bound
  | .casesSum c u v => c.bound + 2 + max u.bound v.bound
  | .tab d _ u => 11 + d.len * (u.bound + 4)
  | .scan d _ _ u v => u.bound + 11 + d.len * (v.bound + 3)

/-- Capacity for temporaries in addition to the input, in words. This
conservative allocation keeps the temporaries of both subexpressions for
a pair and reserves disjoint storage per tabulated cell. At a scan boundary,
only the environment and the current accumulator must be retained. -/
def space {A B : Type} {f : A → B} (p : Code o f) : Nat :=
  match p with
  | .atom _ | .reciprocal => 3
  | .pair u v | .seq u v => u.space + v.space + 2
  | .cond c u v | .casesOpt c u v | .casesSum c u v =>
      c.space + 3 + max u.space v.space
  | .tab d _ u => 3 + d.len * (u.space + 1)
  | .scan _ _ s u v => u.space + 5 + 2 * s.words + v.space

end Code
end LDMI
