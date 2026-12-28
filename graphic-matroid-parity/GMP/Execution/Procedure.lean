import GMP.Execution.Terms
import GMP.Execution.Loop

/-!
# Structured programs without time annotations

Every procedure is a finite tree. Its control structures are composition,
a choice between two subtrees and loops on an already available index.
Read-only terms and linear changes of variables are separate. In
particular a term can access arrays in a borrowed tuple, while an
operation that consumes an array has to pass ownership through a Move.
-/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

inductive Procedure (F : Type) : Type → Type → Type 1
  | value {X Y : Type} {p : X → Y} : Move F p → Procedure F X Y
  | observe {X Y : Type} : Term F X Y → Procedure F X Y
  | input {X Y Z : Type} {p : X → Y} :
      Move F p → Procedure F Y Z → Procedure F X Z
  | output {X Y Z : Type} {p : Y → Z} :
      Procedure F X Y → Move F p → Procedure F X Z
  | frame {W X Y : Type} : Procedure F X Y → Procedure F (W × X) (W × Y)
  | branch {X Y : Type} :
      Term F X Bool → Procedure F X Y → Procedure F X Y → Procedure F X Y
  | bind {X Y Z : Type} :
      Term F X Y → Procedure F (X × Y) Z → Procedure F X Z
  | invoke {X W Y Z : Type} {a : X → W} :
      Scalar F W → View F a → Procedure F W Y → Procedure F (X × Y) Z → Procedure F X Z
  | pipe {X Y Z : Type} : Procedure F X Y → Procedure F Y Z → Procedure F X Z
  | alloc {X Y : Type} {n : X → ℕ} {d : X → Y} :
      Scalar F Y → View F n → View F d → Procedure F X (Array Y)
  | extend {X Y : Type} {n : X → ℕ} {d : X → Y} :
      Scalar F Y → View F n → View F d → Procedure F X (X × Array Y)
  | update {X W Y : Type} {a : X → W × Array Y} {i : X → ℕ} {d : X → Y} :
      Scalar F Y → Move F a → View F i → View F d → Procedure F X (W × Array Y)
  | store {X Y : Type} {a : X → Array Y} {i : X → ℕ} {d : X → Y} :
      Scalar F Y → Move F a → View F i → View F d → Procedure F X (Array Y)
  | reserve : Procedure F ℕ Sparse
  | sparseWrite : Procedure F (Sparse × ℕ × ℕ) Sparse
  | fresh {Y : Type} : Cell F Y → Procedure F Unit (Array Y)
  | append {Y : Type} : Cell F Y → Procedure F (Array Y × Y) (Array Y)
  | exchange {Y : Type} : Cell F Y → Procedure F (ℕ × Array Y × Y) (Array Y × Y)
  | loop {X : Type} {n : X → ℕ} :
      View F n → Procedure F (ℕ × X) X → Procedure F X X
  | untilFlag {X : Type} {n : X → ℕ} :
      View F n → Procedure F (ℕ × X) (X × Bool) → Procedure F X X

def Procedure.eval {X Y : Type} : Procedure F X Y → X → Log Y
  | @Procedure.value _ _ _ p _, x => pureVal (p x)
  | .observe e, x => e.eval x
  | @Procedure.input _ _ _ _ p _ q, x => q.eval (p x)
  | @Procedure.output _ _ _ _ q p _, x => post (p.eval x) q
  | .frame p, x => carry p.eval x
  | .branch b p q, x => choose (b.eval x) (fun _ => p.eval x) (fun _ => q.eval x)
  | .bind e q, x => join (e.eval x) (fun y => q.eval (x,y))
  | @Procedure.invoke _ _ _ _ _ a _ _ p q, x => join (p.eval (a x)) (fun y => q.eval (x,y))
  | .pipe p q, x => join (p.eval x) q.eval
  | @Procedure.alloc _ _ _ n d _ _ _, x => fill (d x) (n x)
  | @Procedure.extend _ _ _ n d _ _ _, x => post (fill (d x) (n x)) fun a => (x,a)
  | @Procedure.update _ _ _ _ a i d _ _ _ _, x =>
    op .store ((a x).1,(a x).2.setIfInBounds (i x) (d x))
  | @Procedure.store _ _ _ a i d _ _ _ _, x =>
    op .store ((a x).setIfInBounds (i x) (d x))
  | .reserve, x => Table.make x
  | .sparseWrite, x => Table.write x
  | .fresh _, x => Execution.fresh x
  | .append _, x => Execution.append x
  | .exchange _, x => Execution.exchange x
  | @Procedure.loop _ _ n _ body, x => repeatFrom body.eval (n x) 0 x
  | @Procedure.untilFlag _ _ n _ body, x => stopFrom body.eval (n x) 0 x

def Procedure.measured (p : Procedure F X Y) (x : X) := erase (p.eval x)

end GMP.Execution
