import NR15.Dawn.Visit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


structure Deck (F : Type) (n : ℕ) where
  pin : Fin n → Fin n
  pole : Fin n → Pile F

def deck (n : ℕ) (z : Cabinet F) : Deck F n := ⟨currentPin n z,piles n z⟩

def high (a : Deck F n) (i : Fin n) := (a.pole i).2.1
def cell (h : Pile F) (d : ℕ) := h.2.2 (h.2.1-(d+1))

def tag (i : Fin n) (m : ℕ) := if u : m < n then (⟨m,u⟩ : Fin n) else i

def head (j : Fin n) (h : Pile F) (i : Fin n) : ℕ → Fin n
  | 0 => j
  | d+1 => tag i (cell h d).2.1

def tip (a : Deck F n) (d : ℕ) (i : Fin n) := head (a.pin i) (a.pole i) i d
def coeff (a : Deck F n) (d : ℕ) (i : Fin n) := (cell (a.pole i) d).2.2.1

def duration (h : Pile F) : ℕ → ℕ
  | 0 => h.1
  | d+1 => (cell h d).1

def zone (a : Deck F n) (d : ℕ) (i : Fin n) :=
  {j | d ≤ high a j ∧ tip a d j = tip a d i}

def lower (a : Deck F n) (x : Fin n → F) : ℕ → Fin n → F
  | 0 => x
  | d+1 => fun i => lower a x d i + coeff a d i * lower a x d (tip a d i)

/-- Vertical consistency of the stored panels. -/
structure Aligned (a : Deck F n) : Prop where
  total : ∀ i d, d ≤ high a i → d ≤ high a (tip a d i)
  center : ∀ i d, d ≤ high a i → tip a d (tip a d i) = tip a d i
  parent : ∀ i d, d ≤ high a i → a.pin (tip a d i) = a.pin i
  pinned : ∀ i d, d < high a i → coeff a d (tip a d i) = 0

variable {d : ℕ} {a : Deck F n} {h g : Pile F}
theorem same_cell (u : Pile.Same g h) (l : d < g.2.1) : cell g d = cell h d := by
  rw [cell,cell,u.cells _ (by omega),u.height]

@[simp] theorem tag_fin (i j : Fin n) : tag i j.val = j := by simp [tag,j.isLt]

theorem head_step (u : Pile.Same g (Pile.pop h)) (t : (Pile.top h).2.1 = j.val)
    (e : d ≤ g.2.1) (k i : Fin n) : head k h i (d+1) = head j g i d := by
  cases d with
  | zero =>
    change tag i (Pile.top h).2.1 = j
    rw [t,tag_fin]
  | succ d =>
    rw [head,head,same_cell u (by omega)]
    simp only [cell,Pile.pop,Nat.sub_sub,Nat.add_comm 1]

theorem cell_step (u : Pile.Same g (Pile.pop h)) (e : d < g.2.1) :
    cell h (d+1) = cell g d := by
  rw [same_cell u e]
  simp only [cell,Pile.pop,Nat.sub_sub,Nat.add_comm 1]

theorem zero_tip (a : Deck F n) (i : Fin n) : tip a 0 i = a.pin i := rfl


end NR15.Ridge
