import FastLDMI.Audit.Field.Source
import FastLDMI.MM.Expr

/-!
A scalar expression can feed the following primitive directly. At
these four fixed instructions the intervening slot is used for a
literal, a bit comparison or a header read. The check below disallows
an isolated use of such a primitive. No program tests its own cost.
-/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F A B : Type} [Field F] [DecidableEq F]

def wired {f : A → B} (p : Op F f) : Bool :=
  match p with
  | .invert | .nonzero | .embed _ | .separate => true
  | _ => false

def fits (D : ℕ → Prop) {A B : Type} {f : A → B} (p : Op F f) : Prop :=
  match p with
  | .basic c => legal D (fun _ => False) c
  | .invert | .nonzero | .bit | .both | .tag _ | .same | .equal | .length | .pick => True
  | @Op.embed _ _ _ n _ => D n
  | @Op.separate _ _ _ n => D n
  | .pair u v => wired u = false ∧ fits D u ∧ wired v = false ∧ fits D v
  | .seq u v => wired u = false ∧ fits D u ∧ fits D v
  | @Op.tab _ _ _ _ _ n _ u => D n ∧ wired u = false ∧ fits D u
  | @Op.sum _ _ _ _ n _ u => D n ∧ wired u = false ∧ fits D u
  | @Op.product _ _ _ L m n k _ _ _ _ => D L ∧ D m ∧ D n ∧ D k

def ready (D : ℕ → Prop) (p : Expr F A B) : Prop := wired p.code = false ∧ fits D p.code

end FastLDMI.Audit.FieldCheck
