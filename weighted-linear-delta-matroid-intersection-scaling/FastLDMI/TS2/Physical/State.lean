import FastLDMI.TS2.Physical.Blocks

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Physical

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

variable {mode : Bool} {s : Slots U}

open Clock
variable {a n m : ℕ} {d : Fin a → V} {D : V → Prop}

structure State (a : ℕ) (K : Type) where
  grade : Clock.Surface a K
  height : Fin a → ℕ
  pick : Fin a → Fin a → Bool

structure Models (d : Fin a → V) (X : Info V K) (z : State a K) : Prop where
  rows : z.grade = X.grade.submatrix d d
  age : ∀ i, z.height i = X.height (d i)
  mem : ∀ i j, z.pick i j = true ↔ d j ∈ X.output (d i)

structure Place (a n m : ℕ) where
  mark : Fin n → Fin a
  hub : Fin n → Fin n
  heavy : Fin n
  root : Fin n
  rim : Fin m → Fin n
  first : Fin m

def Place.slots (p : Place a n m) (X : Info V K) (e : Fin n → V) : Slots (Fin n) where
  hub := p.hub
  height := X.height ∘ e
  usable := univ

def Place.labels (p : Place a n m) : Slots (Fin n) where
  hub := p.hub
  height := 0
  usable := univ

structure Placement (d : Fin a → V) (e : Fin n → V) (x : Bed V K) (h : V)
    (p : Place a n m) : Prop where
  root : e p.root = h
  table : ∀ i, d (p.mark i) = e i
  split : ∀ i, e (p.hub i) = x.m (e i)
  fixed : p.hub p.heavy = p.heavy
  dense : Chip.Dense p.labels p.heavy p.rim

variable {e : Fin n → V} {p : Place a n m} {z : State a K}

theorem Placement.frame (u : Placement d e x h p) (X : Info V K) :
    Frame X x e (p.slots X e) := ⟨u.split,rfl,rfl⟩

theorem Placement.inj (u : Placement d e x h p) (v : Span C e) : Function.Injective p.mark := by
  intro i j b
  exact v.inj (by rw [←u.table,b,u.table])

theorem Placement.dims (u : Placement d e x h p) (v : Span C e) :
    m ≤ n ∧ n ≤ a := by
  constructor
  · simpa using Fintype.card_le_of_injective p.rim u.dense.1
  simpa using Fintype.card_le_of_injective p.mark (u.inj v)

theorem Placement.rows (u : Placement d e x h p) (t : Models d X z) :
    z.grade.submatrix p.mark p.mark = X.grade.submatrix e e := by
  ext i j
  simp only [submatrix_apply,t.rows,u.table]

end Physical

end
end FastLDMI.TS2
