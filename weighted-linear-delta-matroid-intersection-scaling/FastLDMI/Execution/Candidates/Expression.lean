import FastLDMI.Adapt.Pick

/-! # The scalar expressions used in pivot normalization -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

/-- Cells may contain field elements, weights, or bits. A height is a
single weight already in the local environment. In these expressions
the index registers are resident. Each array access fetches a handle and
reads its indexed cell. -/
inductive Expr (K : Type) (n : ℕ) : Type → Type 1 where
  | entry (r : Fin n → K) (j : Fin n) : Expr K n K
  | bit (b : Fin n → Bool) (j : Fin n) : Expr K n Bool
  | price (p : Fin n → ℤ) (j : Fin n) : Expr K n ℤ
  | zero : Expr K n K
  | indicator (i j : Fin n) : Expr K n K
  | origin : Expr K n ℤ
  | height (l : ℤ) : Expr K n ℤ
  | same (i j : Fin n) : Expr K n Bool
  | twice (l : ℤ) : Expr K n ℤ
  | sub (p q : Expr K n K) : Expr K n K
  | mul (p q : Expr K n K) : Expr K n K
  | recip (p : Expr K n K) : Expr K n K
  | add (p q : Expr K n ℤ) : Expr K n ℤ
  | neg (p : Expr K n ℤ) : Expr K n ℤ
  | le (p q : Expr K n ℤ) : Expr K n Bool
  | either (p q : Expr K n Bool) : Expr K n Bool
  | enabled (cut : Bool) (p : Expr K n Bool) : Expr K n Bool
  | select {A : Type} (p : Expr K n Bool) (yes no : Expr K n A) : Expr K n A

variable [Field K]

/-- Eager inputs for the scalar multiplexer. Both candidates are paid
for once. In particular the price and coefficient reads are never
removed when the clipping decision is known beforehand.
For the indicator of a single index, compare, branch and load the
selected field constant. -/
def eval : {A : Type} → Expr K n A → Result A
  | _, .entry r j => ⟨r j,1+1⟩
  | _, .bit b j => ⟨b j,1+1⟩
  | _, .price p j => ⟨p j,1+1⟩
  | _, .zero => ⟨0,1⟩
  | _, .indicator i j => ⟨if i = j then 1 else 0,1+1+1⟩
  | _, .origin => ⟨0,1⟩
  | _, .height l => ⟨l,1⟩
  | _, .same i j => ⟨decide (i = j),1⟩
  | _, .twice l => ⟨l+l,1⟩
  | _, .sub p q =>
    let a := eval p
    let b := eval q
    ⟨a.value-b.value,a.cost+b.cost+1⟩
  | _, .mul p q =>
    let a := eval p
    let b := eval q
    ⟨a.value*b.value,a.cost+b.cost+1⟩
  | _, .recip p =>
    let a := eval p
    ⟨1/a.value,a.cost+1⟩
  | _, .add p q =>
    let a := eval p
    let b := eval q
    ⟨a.value+b.value,a.cost+b.cost+1⟩
  | _, .neg p =>
    let a := eval p
    ⟨-a.value,a.cost+1⟩
  | _, .le p q =>
    let a := eval p
    let b := eval q
    ⟨decide (a.value ≤ b.value),a.cost+b.cost+1⟩
  | _, .either p q =>
    let a := eval p
    let b := eval q
    ⟨a.value || b.value,a.cost+b.cost+1⟩
  | _, .enabled cut p =>
    let a := eval p
    ⟨decide (cut ≤ a.value),a.cost+1⟩
  | _, .select p u v =>
    let d := eval p
    let a := eval u
    let b := eval v
    ⟨if d.value then a.value else b.value,d.cost+a.cost+b.cost+1⟩

end
end FastLDMI.Candidates
