import NR53.ViewKernel

/-! Only copies of scalar records and one-dimensional arrays of such records may cross the boundary. Vector tails are constant after copying the requested prefix. -/
set_option autoImplicit false
namespace NR53.Scope
variable {F : Type} [Field F] [DecidableEq F]

inductive Cell (F : Type) : Type → Type 1 where
  | nat (c : ℕ) : Cell F ℕ
  | int (c : ℤ) : Cell F ℤ
  | fld (c : F) : Cell F F
  | bit (c : Bool) : Cell F Bool
  | pair {X Y} (x : Cell F X) (y : Cell F Y) : Cell F (X × Y)

namespace Cell

def val : {A : Type} → Cell F A → A
  | _,.nat c => c
  | _,.int c => c
  | _,.fld c => c
  | _,.bit c => c
  | _,.pair a b => (a.val,b.val)

def size : {A : Type} → Cell F A → ℕ
  | _,.pair a b => a.size+b.size
  | _,_ => 1

end Cell

inductive Seal (F : Type) : Type → Type 1 where
  | one {X} (a : Cell F X) : Seal F X
  | vec {X} (a : Cell F X) : Seal F (ℕ → X)
  | pair {X Y} (a : Seal F X) (b : Seal F Y) : Seal F (X × Y)

namespace Seal

def copy (n : ℕ) : {A : Type} → Seal F A → A → A
  | _,.one _,x => x
  | _,.vec a,x => fun i => if i < n then x i else a.val
  | _,.pair a b,x => (a.copy n x.1,b.copy n x.2)

def charge (n : ℕ) : {A : Type} → Seal F A → ℕ
  | _,.one _ => 0
  | _,.vec a => a.size+1+(1+n*(1+1+2))
  | _,.pair a b => a.charge n + b.charge n

def bill (q n : ℕ) : {A : Type} → Seal F A → ℕ
  | _,.one _ => 0
  | _,.vec a => a.size+1+(1+n*(q+1+2))
  | _,.pair a b => a.bill q n + b.bill q n

end Seal

variable {X Y : Type}

abbrev Sheets (F : Type) := ℕ → ℕ → ℕ → F
abbrev ReaderChip (F X : Type) := Chip F (X × ℕ × ℕ × ℕ) F

def sheets (a : ReaderChip F X) (w : ℕ) (x : X) : Sheets F :=
  fun t i j => a.eval w (x,t,i,j)

/-- Each array read issued by the body occupies one slot in the calling
context and room for one complete scalar expression. Only actual reads
use these slots. The copy pass reads one entry before each write. -/
def invoke (q : ℕ) (a : ReaderChip F X) (b : Seal F Y)
    (f : ℕ → X × Sheets F → Y × ℕ) (x : (X × ℕ) × ℕ) : Y × ℕ :=
  let u := q * (1+a.charge x.1.2)
  let y := f u (x.1.1,sheets a x.1.2 x.1.1)
  (b.copy x.2 y.1,y.2 + b.bill u x.2)

end NR53.Scope
