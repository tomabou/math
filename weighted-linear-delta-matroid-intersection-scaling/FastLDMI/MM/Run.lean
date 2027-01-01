import FastLDMI.MM.Kernel
import FastLDMI.MM.Stack

/-!
All parameters of `Seed` are fixed before the input and before the field.
Every coefficient is built using only zero, one, addition and subtraction.
Matrices use an array of row references. A missing row in a resize is
represented by a shared zero row, materialized before the copy begins.
-/

namespace FastLDMI.MM

structure Seed where
  base : Nat
  base_ge : 2 ≤ base
  a : Nat
  b : Nat
  c : Nat
  rank : Nat
  tables : Tables Int a b c rank

variable {F A : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
variable {m n k u v a b c r h : Nat}

namespace Program

def natural : Nat → Program F A F
  | 0 => zero
  | i+1 => (natural i).add one

def integer : Int → Program F A F
  | .ofNat i => natural i
  | .negSucc i => sub zero (natural (i+1))

def coefficients (w : Tensor Int r m n) : Program F A (Tensor F r m n) :=
  pack fun t => pack fun i => pack fun j => integer (w t i j)

def load (w : Tables Int a b c r) : Program F A (Tables F a b c r) :=
  pair (coefficients w.1) (pair (coefficients w.2.1) (coefficients w.2.2))

/-- Crop or zero-pad in either direction. Form one row of `n` zeros,
then tabulate the destination using two scalar checked accesses. -/
def resize (d : Program F A (Bound u)) (e : Program F A (Bound v))
    (x : Program F A (Mat F m n)) : Program F A (Mat F u v) :=
  let ctx := pair (pair d e) (pair x (tab (extent n) zero))
  let z : Program F ((Bound u × Bound v) × Mat F m n × (Fin n → F))
       ((Bound u × Bound v) × Mat F m n × (Fin n → F)) := arg
  let mat := z.right.left
  let row := z.right.right
  ctx.pipe <| tab2 z.left.left z.left.right <|
    (mat.up.up.safe snd.up row.up.up).safe snd zero

/-- Build the fixed tables and both padded inputs. -/
def padded (w : Tables Int a b c r) (m n k h : Nat) :
    Program F (Stack a b c h × Inputs F m n k) (Task F a b c r h) :=
  let s : Program F (Stack a b c h × Inputs F m n k) (Stack a b c h) := fst
  let z : Program F (Stack a b c h × Inputs F m n k) (Inputs F m n k) := snd
  pair s <| pair (load w) <|
    pair (resize s.rows s.mid z.left) (resize s.mid s.cols z.right)

/-- Assemble the kernel, including padding and the final copy. -/
def full (w : Tables Int a b c r) (m n k h : Nat) :
    Program F (Stack a b c h × Inputs F m n k) (Mat F m n) :=
  ((padded w m n k h).pipe (power a b c r h)).pipe (resize (extent m) (extent n) arg)

end Program

/-- The closed evaluation. Bind the size computation once and pass the
two-slot context consisting of its stack reference and the input reference. -/
def Seed.run (s : Seed) (N : Nat) (X : Mat F m k) (Y : Mat F k n) :
    Result (Mat F m n) :=
  let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
  let z := (Program.full s.tables m n k d.value.height).run (d.value.stack,(X,Y))
  ⟨z.value,d.cost + 1 + 2 + z.cost⟩

/-- Exact cost of this invocation according to the interpreter. -/
def Seed.work (s : Seed) (F : Type) [Zero F] [One F] [Add F] [Sub F] [Mul F]
    (N m n k : Nat) : Nat :=
  let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
  d.cost + 1 + 2 + (Program.full (F := F) s.tables m n k d.value.height).work

theorem Seed.run_eq (s : Seed) (N : Nat) (X : Mat F m k) (Y : Mat F k n) :
    let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
    s.run N X Y =
      ⟨(Program.full s.tables m n k d.value.height).val (d.value.stack,(X,Y)), s.work F N m n k⟩ := by
  simp only [run, work, Program.run_eq]

/-- Even a seed without the mathematical tensor identity has a unique
finite execution. Correctness of the product will use that identity. -/
theorem Seed.run_unique (s : Seed) (N : Nat) (X : Mat F m k) (Y : Mat F k n) :
    ∃ z, s.run N X Y = z ∧ z.cost = s.work F N m n k ∧
      ∀ y, s.run N X Y = y → y = z :=
  ⟨s.run N X Y, rfl, by rw [run_eq], fun _ h => h.symm⟩

end FastLDMI.MM
