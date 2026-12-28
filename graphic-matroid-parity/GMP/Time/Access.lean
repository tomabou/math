import GMP.Time.Reserve

/-!
# Structural rules for high-level pseudocode

Projection from a fixed tuple and passing a reference require no array
work. A scalar can be used more than once. An array may be observed by
many reads but a change moves ownership to the returned value. In
particular neither copying nor comparing a whole array is a primitive.
-/

namespace GMP.Cost

/-- Values admissible at one cell of a fixed-format table. Tuple
widths are fixed by the program, independently of input size. -/
inductive Scalar (F : Type) : Type → Prop
  | unit : Scalar F Unit
  | index : Scalar F ℕ
  | bit : Scalar F Bool
  | field : Scalar F F
  | pair {X Y} : Scalar F X → Scalar F Y → Scalar F (X × Y)

/-- Pure views in a read-only expression. The only arbitrary constants
are scalars. No constructor evaluates an operation on its argument. -/
inductive View (F : Type) : {X Y : Type} → (X → Y) → Prop
  | arg {X} : View F (fun x : X => x)
  | lit {X Y} (s : Scalar F Y) (y : Y) : View F (fun _ : X => y)
  | fst {X Y Z} {p : X → Y × Z} : View F p → View F (fun x => (p x).1)
  | snd {X Y Z} {p : X → Y × Z} : View F p → View F (fun x => (p x).2)
  | pair {X Y Z} {p : X → Y} {q : X → Z} :
      View F p → View F q → View F (fun x => (p x,q x))
  | comp {X Y Z} {p : X → Y} {q : Y → Z} :
      View F p → View F q → View F (fun x => q (p x))

/-- A linear change of the working tuple. No array can be duplicated,
even by retaining both a pre-update and a post-update reference.
Scalars can freely be copied out of the tuple. -/
inductive Move (F : Type) : {X Y : Type} → (X → Y) → Prop
  | arg {X} : Move F (fun x : X => x)
  | save {X Y} {p : X → Y} :
      Scalar F Y → View F p → Move F (fun x => (x,p x))
  | take {X Y} {p : X → Y} :
      Scalar F Y → View F p → Move F p
  | fst {X Y} : Move F (fun x : X × Y => x.1)
  | snd {X Y} : Move F (fun x : X × Y => x.2)
  | swap {X Y} : Move F (fun x : X × Y => (x.2,x.1))
  | assoc {X Y Z} : Move F (fun x : (X × Y) × Z => (x.1.1,x.1.2,x.2))
  | unassoc {X Y Z} : Move F (fun x : X × Y × Z => ((x.1,x.2.1),x.2.2))
  | split {X Y Z W} {p : X → Y} {q : Z → W} :
      Move F p → Move F q → Move F (fun x : X × Z => (p x.1,q x.2))
  | comp {X Y Z} {p : X → Y} {q : Y → Z} :
      Move F p → Move F q → Move F (fun x => q (p x))

/-- Operation on two ordinary indices. There is no encoding,
exponentiation or parallel bit-vector operation in the language. -/
inductive IndexOp : {Y : Type} → (ℕ → ℕ → Run Y) → Prop
  | lt : IndexOp Cost.lt
  | le : IndexOp Cost.le
  | eq : IndexOp Cost.eq
  | add : IndexOp Cost.add
  | sub : IndexOp Cost.sub
  | mul : IndexOp Cost.mul
  | div : IndexOp Cost.div
  | mod : IndexOp Cost.mod

inductive FieldOp (F : Type) [Field F] : (F → F → Run F) → Prop
  | add : FieldOp F fadd
  | sub : FieldOp F fsub
  | mul : FieldOp F fmul
  | div : FieldOp F fdiv

/-- Read-only expressions return scalars and can be used without
consuming the original working tuple. The binder in a let expression
is an explicitly checked program on the enlarged tuple. -/
inductive Expr (F : Type) [Field F] [DecidableEq F] : {X Y : Type} → (X → Run Y) → Prop
  | value {X Y} {p : X → Y} :
      Scalar F Y → View F p → Expr F (fun x => ret (p x))
  | idx {X Y} {op : ℕ → ℕ → Run Y} {p q : X → ℕ} :
      IndexOp op → View F p → View F q → Expr F (fun x => op (p x) (q x))
  | field {X} {op : F → F → Run F} {p q : X → F} :
      FieldOp F op → View F p → View F q → Expr F (fun x => op (p x) (q x))
  | isZero {X} {p : X → F} : View F p → Expr F (fun x => Cost.isZero (p x))
  | neg {X} {p : X → Bool} : View F p → Expr F (fun x => Cost.neg (p x))
  | conj {X} {p q : X → Bool} :
      View F p → View F q → Expr F (fun x => Cost.conj (p x) (q x))
  | disj {X} {p q : X → Bool} :
      View F p → View F q → Expr F (fun x => Cost.disj (p x) (q x))
  | read {X Y} {p : X → Array Y} {i : X → ℕ} {d : X → Y} :
      Scalar F Y → View F p → View F i → View F d →
        Expr F (fun x => Cost.read (p x) (i x) (d x))
  | sparseRead {p : Backing × ℕ → Run ℕ} :
      Expr F p → (∀ s a, Sparse.Models s a → ∀ i, p (a,i) = Cost.Sparse.probe (s,i)) →
      Expr F Cost.Sparse.probe
  | size {X Y} {p : X → Array Y} :
      View F p → Expr F (fun x => Cost.size (p x))
  | branch {X Y} {b : X → Run Bool} {p q : X → Run Y} :
      Expr F b → Expr F p → Expr F q →
        Expr F (fun x => Cost.branch (b x) (fun _ => p x) (fun _ => q x))
  | bind {X Y Z} {p : X → Run Y} {q : X × Y → Run Z} :
      Expr F p → Expr F q → Expr F (fun x => Cost.bind (p x) (fun y => q (x,y)))
  | input {X Y Z} {p : X → Y} {q : Y → Run Z} :
      View F p → Expr F q → Expr F (fun x => q (p x))

namespace Expr

variable {F X Y : Type} [Field F] [DecidableEq F]

theorem scalar {p : X → Run Y} (h : Expr F p) : Scalar F Y := by
  induction h with
  | value s _ => exact s
  | idx op _ _ =>
    cases op <;> first | exact .bit | exact .index
  | field => exact .field
  | isZero | neg | conj | disj => exact .bit
  | read s _ _ _ => exact s
  | size | sparseRead => exact .index
  | branch _ _ _ _ yes _ => exact yes
  | bind _ _ _ out => exact out
  | input _ _ out => exact out

end Expr
end GMP.Cost
