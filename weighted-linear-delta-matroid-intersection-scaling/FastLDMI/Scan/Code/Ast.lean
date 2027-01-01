import FastLDMI.Scan.State
import LDMI.Scale

/-!
# Unit operations for the first-contact search

The only index space is a finite input range or a tagged union of
ranges. Functions are references to input tables or to tables already
built by a loop. Products and options store scalar or reference fields.
The two indices of a program are a static upper bound and its value
function. Neither is an execution time. The interpreter counts operations
on the very same branches and accumulator sequence that produce the result.
-/

open LDMI
namespace FastLDMI.Scan.Machine
open Star

inductive Atom (V K : Type) [DecidableEq V] [Field K] [DecidableEq K] :
    {A B : Type} → (A → B) → Type 1 where
  | copy {A} : Atom V K (@id A)
  | left {A B} : Atom V K (@Prod.fst A B)
  | right {A B} : Atom V K (@Prod.snd A B)
  | read {B} : Atom V K (fun x : (V → B) × V => x.1 x.2)
  | indexEq : Atom V K (fun x : V × V => decide (x.1 = x.2))
  | slot {A} (k : Bool) : Atom V K (fun _ : A => k)
  | kind {A} (k : Kind) : Atom V K (fun _ : A => k)
  | isKind (k : Kind) : Atom V K (fun x : Kind => decide (x = k))
  | no {A B} : Atom V K (fun _ : A => (none : Option B))
  | yes {B} : Atom V K (@some B)
  | not : Atom V K Bool.not
  | both : Atom V K (fun x : Bool × Bool => x.1 && x.2)
  | either : Atom V K (fun x : Bool × Bool => x.1 || x.2)
  | zero {A} : Atom V K (fun _ : A => (0 : K))
  | one {A} : Atom V K (fun _ : A => (1 : K))
  | isZero : Atom V K (fun a : K => decide (a = 0))
  | minus : Atom V K (fun x : K × K => x.1 - x.2)
  | times : Atom V K (fun x : K × K => x.1 * x.2)
  | quotient : Atom V K (fun x : K × K => if x.2 = 0 then 0 else x.1 / x.2)
  | init {A} : Atom V K (fun _ : A => (0 : ℕ))
  | inc : Atom V K (fun x : ℕ => x + 1)
  | less : Atom V K (fun x : ℕ × ℕ => decide (x.1 < x.2))
  | hub : Atom V K (@Data.hub V K _)
  | table : Atom V K (fun d : Data V K => (d.B : V → V → K))
  | row : Atom V K (@Data.c V K _)
  | tags : Atom V K (@State.tag V K)
  | kinds : Atom V K (@State.kind V K)
  | stamps : Atom V K (@State.stamp V K)
  | sides : Atom V K (@State.side V K)
  | coefficients : Atom V K (@State.coeff V K)
  | flags : Atom V K (@State.seen V K)
  | parents : Atom V K (@State.first V K)
  | clock : Atom V K (@State.last V K)

variable {V K A B C : Type} [DecidableEq V] [Field K] [DecidableEq K]

/-- The division instruction checks zero and branches before the
scalar division or writing a zero. All other leaves use one operation. -/
def Atom.time {f : A → B} (a : Atom V K f) : ℕ :=
  match a with
  | .quotient => 1+1+1
  | _ => 1

/-- The bound index is computed compositionally. For conditionals it
covers both alternatives. Only the executed branch contributes time. -/
inductive Code (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → ℕ → (A → B) → Type 1 where
  | atom {A B} {f : A → B} (a : Atom V K f) : Code d K a.time f
  | pair {A B C n m} {f : A → B} {g : A → C} :
      Code d K n f → Code d K m g → Code d K (n+m+2) (fun x => (f x,g x))
  | seq {A B C n m} {f : A → B} {g : B → C} :
      Code d K n f → Code d K m g → Code d K (n+m+1) (fun x => g (f x))
  | bind {A B C n m} {f : A → B} {g : A × B → C} :
      Code d K n f → Code d K m g → Code d K (n+m+3) (fun x => g (x,f x))
  | branch {A B n m k} {p : A → Bool} {f g : A → B} :
      Code d K k p → Code d K n f → Code d K m g →
      Code d K (k+1+n+m) (fun x => if p x then f x else g x)
  | option {A B C n m k} {p : A → Option C} {f : A → B} {g : A × C → B} :
      Code d K k p → Code d K n f → Code d K m g →
      Code d K (k+3+n+m) (fun x => match p x with | none => f x | some y => g (x,y))
  | tab {A B n} {f : A × V → B} :
      Code d K n f → Code d K (4 + d.len*(n+4)) (fun x i => f (x,i))
  | fold {A B n m} {f : A → B} {g : (A × V) × B → B} :
      Code d K n f → Code d K m g → Code d K (n+4+d.len*(m+4))
        (fun x => d.indices.foldl (fun y i => g ((x,i),y)) (f x))
  | record {A a b c e f g h k}
      {t : A → V → V} {u : A → V → Kind} {v : A → V → ℕ} {w : A → V → V}
      {r : A → V → K} {s : A → V → Bool} {l : A → V → Option V} {j : A → ℕ} :
      Code d K a t → Code d K b u → Code d K c v → Code d K e w →
      Code d K f r → Code d K g s → Code d K h l → Code d K k j →
      Code d K (a+b+c+e+f+g+h+k+8)
        (fun x => State.mk (t x) (u x) (v x) (w x) (r x) (s x) (l x) (j x))
  | cap {A B n m} {f : A → B} :
      Code d K n f → n ≤ m → Code d K m f

end FastLDMI.Scan.Machine
