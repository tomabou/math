import FastLDMI.Numeric.Entry.Initial
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Scalar expressions for entry tables

Each instruction is indexed by what it computes. Index sums are tagged
unions of scalar indices. Equality compares the tags and then recursively
compares a single index. A table on a sum is initialized by two ordinary
table loops. A table of tables represents a matrix.
-/

namespace FastLDMI.Numeric.Entry.Code

/-- Shapes of scalar keys. Neither matrices nor variable-length sequences
can occur as keys. -/
inductive Key : Type → Type 1
  | ix (m : ℕ) : Key (Fin m)
  | sum {A B : Type} : Key A → Key B → Key (A ⊕ B)

namespace Key

variable {A : Type}

/-- Compare the tags, followed by one payload comparison if equal. -/
def time {A} (p : Key A) (x y : A) : ℕ :=
  match p with
  | .ix _ => 1
  | .sum a b => 4 + match x,y with
    | .inl u,.inl v => a.time u v
    | .inr u,.inr v => b.time u v
    | _,_ => 0

def bound {A} (p : Key A) : ℕ :=
  match p with
  | .ix _ => 1
  | .sum a b => 4 + a.bound + b.bound

theorem time_le (p : Key A) (x y : A) : p.time x y ≤ p.bound := by
  induction p with
  | ix => exact le_rfl
  | sum a b l r =>
    rcases x with x|x <;> rcases y with y|y <;> simp only [time,bound]
    · have := l x y
      omega
    · omega
    · omega
    · have := r x y
      omega

end Key

/-- Products of references, tagged indices and scalar operations.
The field operations here are sufficient for entry materialization. -/
inductive Op (K : Type) [Field K] : {A B : Type} → (A → B) → Type 1
  | iden {A} : Op K (@id A)
  | left {A B} : Op K (@Prod.fst A B)
  | right {A B} : Op K (@Prod.snd A B)
  | read {A B} : Op K (fun u : (A → B) × A => u.1 u.2)
  | member {m} : Op K (fun u : Finset (Fin m) × Fin m => decide (u.2 ∈ u.1))
  | bit {A} (b : Bool) : Op K (fun _ : A => b)
  | first {m} {A} (h : 0 < m) : Op K (fun _ : A => (⟨0,h⟩ : Fin m))
  | natZero {A} : Op K (fun _ : A => (0 : ℕ))
  | coord {m n} (h : m = n) : Op K (@Fin.cast m n h)
  | l {A B} : Op K (@Sum.inl A B)
  | r {A B} : Op K (@Sum.inr A B)
  | zero {A} : Op K (fun _ : A => (0 : K))
  | one {A} : Op K (fun _ : A => (1 : K))
  | add : Op K (fun u : K × K => u.1 + u.2)
  | mul : Op K (fun u : K × K => u.1 * u.2)
  | div : Op K (fun u : K × K => u.1 / u.2)
  | isZero [DecidableEq K] : Op K (fun u : K => decide (u = 0))
  | sub : Op K (fun u : K × K => u.1 - u.2)
  | neg : Op K (fun x : K => -x)
  | fromNat : Op K (fun x : ℕ => (x : ℤ))
  | constant {A} (v : ℕ) (small : v ≤ 2) : Op K (fun _ : A => (v : ℤ))
  | plus : Op K (fun x : ℤ × ℤ => x.1 + x.2)
  | minus : Op K (fun x : ℤ × ℤ => x.1 - x.2)
  | times : Op K (fun x : ℤ × ℤ => x.1 * x.2)
  | negate : Op K (fun x : ℤ => -x)
  | halve : Op K (fun x : ℤ => x / 2)
  | tree {V I} : Op K (fun p : Canopy V I K => p.tree)
  | site {V I} : Op K (fun p : Canopy V I K => p.site)
  | contact {V I} : Op K (fun p : Canopy V I K => p.contact)
  | coeff {V I} : Op K (fun p : Canopy V I K => p.coeff)
  | price {V I} : Op K (fun p : Canopy V I K => p.q)
  | verts {T V} : Op K (fun z : Tree T V => z.verts)
  | edges {T V} : Op K (fun z : Tree T V => z.edges)
  | src {T V} : Op K (fun z : Tree T V => z.src)
  | dst {T V} : Op K (fun z : Tree T V => z.dst)
  | shade {T V} : Op K (fun z : Tree T V => z.shade)
  | side {T V} : Op K (fun z : Tree T V => z.side)
  | pos {T V} : Op K (fun z : Tree T V => z.pos)
  | len {T V} : Op K (fun z : Tree T V => z.len)

end FastLDMI.Numeric.Entry.Code
