import NR15.Root.NoCycle
import NR15.Root.ColorTable

/-! Public interface of the capped ordered-star computation. Black
axes precede white axes. Only black-by-all rows are physically read.
All ids start at 0. In a result the id of a selected arm is offset by
one, leaving 0 for the blank choice of a star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Port
open NR53 NR53.Branched NR53.Skew NR15.Root.Board Finset
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {Y : J → Type} [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (Y i)] {o u : ∀ i,Y i} {rank : ∀ i,Y i → ℕ}
  {M : Matrix (Plain I Y) (Plain I Y) F} {W : Finset I}
  {χ : Plain I Y → Bool} {id : Plain I Y → ℕ}

abbrev View (F : Type) := (ℕ × ℕ) × Grid F × Mem ℕ × Mem ℕ × Mem ℕ
abbrev Input (F : Type) := View F × ℕ
abbrev Answer := ℕ × Mem ℕ × Mem Bool

def total (v : View F) := v.1.1
def black (v : View F) := v.1.2
def row (v : View F) := v.2.1
def kind (v : View F) := v.2.2.1
def own (v : View F) := v.2.2.2.1
def height (v : View F) := v.2.2.2.2

def edge (v : View F) (i j : ℕ) : F :=
  if i < black v then row v i j else if j < black v then 0 - row v j i else 0

def present (W : Finset I) (o : ∀ i,Y i) : Plain I Y → Prop
  | .inl (.inl i) => i ∈ W
  | .inl (.inr _) => True
  | .inr ⟨i,y⟩ => o i ≠ y

def sort : Plain I Y → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

def stem : Plain I Y → Plain I Y
  | .inl k => .inl k
  | .inr ⟨i,_⟩ => .inl (.inr i)

def price (rank : ∀ i,Y i → ℕ) : Plain I Y → ℕ
  | .inl _ => 0
  | .inr ⟨i,y⟩ => rank i y

structure Stored (M : Matrix (Plain I Y) (Plain I Y) F) (W : Finset I)
    (o : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (χ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) : Prop where
  size : black v ≤ total v
  bij : Set.BijOn id {k | present W o k} {j | j < total v}
  kind : ∀ k, present W o k → Port.kind v (id k) = sort k
  own : ∀ k, present W o k → Port.own v (id k) = id (stem k)
  height : ∀ k, present W o k → Port.height v (id k) = price rank k
  color : ∀ k, present W o k → (id k < black v ↔ χ k = true)
  matrix : ∀ k, present W o k → ∀ l, present W o l → edge v (id k) (id l) = M k l

def chosen (id : Plain I Y → ℕ) (o u : ∀ i,Y i) (i : J) :=
  if o i = u i then 0 else id (.inr ⟨i,u i⟩) + 1

structure Returns (id : Plain I Y → ℕ) (o u : ∀ i,Y i) (W V : Finset I) (t : ℕ)
    (y : Answer) : Prop where
  count : y.1 = t
  arm : ∀ i, y.2.1 (id (.inl (.inr i))) = chosen id o u i
  live : ∀ i ∈ W, y.2.2 (id (.inl (.inl i))) = true ↔ i ∈ V

section
variable {n r : ℕ} {S T : Selection r}
  {m : Fin n → Fin n} {g : ↥S → Fin n}
  {M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F}
  {id : Plain (Fin n) Y → ℕ}

def Correct (M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F)
    (m : Fin n → Fin n) (g : ↥S → Fin n) (o : ∀ i,Y i) (rank : ∀ i,Y i → ℕ)
    (id : Plain (Fin n) Y → ℕ) (G : ℕ) (y : Answer) :=
  ∃ (T : Selection r) (u : ∀ i,Y i), Machine M m g rank o T u y.1 ∧ y.1 ≤ G ∧
    (y.1 < G → Halted M rank o u (axes m g T) (Units.pending m g T)) ∧
    Returns id o u (axes m g ∅) (Units.pending m g T) y.1 y

end

end NR15.Root.Port
