import GMP.Execution.Procedure
import GMP.Execution.ScalarTerm

/-!
# High-level pseudocode over a field

The program is a finite tree. Its only data operands are fixed scalar
literals and uses of the working tuple. There is no function literal,
time parameter, unbounded recursion or instruction for consulting a log.

A record has a fixed format. A dense array moves by index and a sparse
array by three indices. Mutation consumes the old owner. A read-only
expression returns only scalars, so it cannot duplicate an owner.
-/

namespace GMP.Execution

open GMP.Cost ScalarTrace

variable {F X Y : Type}

inductive Code (F : Type) : Type → Type → Type 1
  | value {X Y : Type} : Transfer F X Y → Code F X Y
  | observe {X Y : Type} : ScalarTerm F X Y → Code F X Y
  | input {X Y Z : Type} : Transfer F X Y → Code F Y Z → Code F X Z
  | output {X Y Z : Type} : Code F X Y → Transfer F Y Z → Code F X Z
  | frame {W X Y : Type} : Code F X Y → Code F (W × X) (W × Y)
  | branch {X Y : Type} : ScalarTerm F X Bool → Code F X Y → Code F X Y → Code F X Y
  | bind {X Y Z : Type} : ScalarTerm F X Y → Code F (X × Y) Z → Code F X Z
  | invoke {X W Y Z : Type} : Format F false W → ReadView F X W →
      Code F W Y → Code F (X × Y) Z → Code F X Z
  | pipe {X Y Z : Type} : Code F X Y → Code F Y Z → Code F X Z
  | alloc {X Y : Type} : Format F false Y → ReadView F X ℕ → ReadView F X Y →
      Code F X (Array Y)
  | extend {X Y : Type} : Format F false Y → ReadView F X ℕ → ReadView F X Y →
      Code F X (X × Array Y)
  | update {X W Y : Type} : Format F false Y → Transfer F X (W × Array Y) →
      ReadView F X ℕ → ReadView F X Y → Code F X (W × Array Y)
  | store {X Y : Type} : Format F false Y → Transfer F X (Array Y) →
      ReadView F X ℕ → ReadView F X Y → Code F X (Array Y)
  | reserve : Code F ℕ Sparse
  | sparseWrite : Code F (Sparse × ℕ × ℕ) Sparse
  | fresh {Y : Type} : Format F true Y → Code F Unit (Array Y)
  | append {Y : Type} : Format F true Y → Code F (Array Y × Y) (Array Y)
  | exchange {Y : Type} : Format F true Y → Code F (ℕ × Array Y × Y) (Array Y × Y)
  | loop {X : Type} : ReadView F X ℕ → Code F (ℕ × X) X → Code F X X
  | untilFlag {X : Type} : ReadView F X ℕ → Code F (ℕ × X) (X × Bool) → Code F X X

namespace Code

variable [Field F] [DecidableEq F]

/-- The answer and scalar events are returned by the same recursion. -/
def eval {X Y : Type} : Code F X Y → X → Log Y
  | .value v, x => pureVal (v.run x)
  | .observe t, x => t.eval x
  | .input v q, x => q.eval (v.run x)
  | .output p v, x => post (p.eval x) v.run
  | .frame p, x => carry p.eval x
  | .branch b p q, x => choose (b.eval x) (fun _ => p.eval x) (fun _ => q.eval x)
  | .bind t q, x => join (t.eval x) (fun y => q.eval (x,y))
  | .invoke _ v p q, x => join (p.eval (v.run x)) (fun y => q.eval (x,y))
  | .pipe p q, x => join (p.eval x) q.eval
  | .alloc d n v, x => fillCells d (v.run x) (n.run x)
  | .extend d n v, x => post (fillCells d (v.run x) (n.run x)) (Prod.mk x)
  | .update d a i v, x =>
    let z := a.run x
    post (ScalarTrace.set d z.2 (i.run x) (v.run x)) (Prod.mk z.1)
  | .store d a i v, x => ScalarTrace.set d (a.run x) (i.run x) (v.run x)
  | .reserve, x => Table.make x
  | .sparseWrite, x => Table.write x
  | .fresh _, x => Execution.fresh x
  | .append d, x => ScalarTrace.extend d x
  | .exchange d, x => ScalarTrace.replace d x
  | .loop n p, x => repeatFrom p.eval (n.run x) 0 x
  | .untilFlag n p, x => stopFrom p.eval (n.run x) 0 x

/-- Forget field widths to use the fixed-record analysis. -/
def base {X Y : Type} : Code F X Y → Procedure F X Y
  | .value v => .value v.valid
  | .observe t => .observe t.base
  | .input v q => .input v.valid q.base
  | .output p v => .output p.base v.valid
  | .frame p => .frame p.base
  | .branch b p q => .branch b.base p.base q.base
  | .bind t q => .bind t.base q.base
  | .invoke d v p q => .invoke d.scalar v.valid p.base q.base
  | .pipe p q => .pipe p.base q.base
  | .alloc d n v => .alloc d.scalar n.valid v.valid
  | .extend d n v => .extend d.scalar n.valid v.valid
  | .update d a i v => .update d.scalar a.valid i.valid v.valid
  | .store d a i v => .store d.scalar a.valid i.valid v.valid
  | .reserve => .reserve
  | .sparseWrite => .sparseWrite
  | .fresh d => .fresh d.cell
  | .append d => .append d.cell
  | .exchange d => .exchange d.cell
  | .loop n p => .loop n.valid p.base
  | .untilFlag n p => .untilFlag n.valid p.base

end Code
end GMP.Execution
