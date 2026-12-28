import GMP.Panels.Dispatch

/-!
# Interface of an indexed panel

All labels transmitted to the scalar program are ordinary indices.
The evidence of the relation between a label and its mathematical row is
used only in proofs. A directory may change its internal representation
during a probe, provided that it continues to describe the same panel.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost

/-- Rectangle, row. -/
abbrev Delete := ℕ × ℕ
/-- Rectangle, retiring color, surviving color. -/
abbrev Join := ℕ × ℕ × ℕ
/-- Rectangle, row, initial color. -/
abbrev Insert := ℕ × ℕ × ℕ
/-- Rectangle, the two side flags, actual column indices, actual row indices. -/
abbrev Advance := ℕ × (Bool × Bool) × (ℕ × ℕ) × (ℕ × ℕ)

structure Directory (S : Type) where
  seek : Routine Bit (S × Request) (S × Reply)
  erase : Routine Bit (S × Delete) S
  merge : Routine Bit (S × Join) S
  insert : Routine Bit (S × Insert) S
  advance : Routine Bit (S × Advance) S
  dispose : Routine Bit (S × ℕ) S

/-- Only the row names and the numeric data being compared are visible. -/
structure Lookup (R : Type) where
  front : Front R
  address : R → ℕ
  color : R → ℕ
  row_inj : Function.Injective address
  color_inj : Function.Injective color
  c : R → Bit
  d : R → Bit

namespace Lookup

variable {R : Type} (L : Lookup R)

def column (selector : ℕ) : R → Bit :=
  if selector = 0 then L.c else if selector = 1 then L.d else L.c + L.d

def tint (i : R) := L.color (L.front.tint i)

def report (i : R) : Reply :=
  (true,L.address i,L.tint i,L.c i,L.d i)

def Accepts (selector : ℕ) (ban : Bool × ℕ) (i : R) : Prop :=
  L.front.keep i = true ∧ L.column selector i ≠ 0 ∧ (ban.1 = true → L.tint i ≠ ban.2)

/-- A witness or a genuine negative answer. The fields of a negative reply
are ignored except for the first Boolean. -/
def Answers (selector : ℕ) (ban : Bool × ℕ) (z : Reply) : Prop :=
  (z.1 = false ∧ ∀ i, ¬ L.Accepts selector ban i) ∨
  ∃ i, L.Accepts selector ban i ∧ z = L.report i

def Sound (code : Signal) : Prop :=
  ∃ e, Correct L.front L.c L.d e ∧
    match e with
    | .eraseLeft => code = (0,0,0)
    | .eraseRight => code = (1,0,0)
    | .equal => code = (2,0,0)
    | .mono t => ∃ i, L.front.keep i = true ∧ L.front.tint i = t ∧ L.c i ≠ 0 ∧
        code = (3,L.color t,L.address i)
    | .down i j => code = (4,L.address i,L.address j)

/-- One column is supported in a single color of the pending rows. -/
def Confined := ∃ d, L.front.On L.c d ∨ L.front.On L.d d

/-- The third query may repeat the second one when the support
restriction makes the sum unnecessary. In that case it must
still return an exact answer for the second column. -/
def Verified (j : ℕ) (b : Bool × ℕ) (z : Reply) :=
  L.Answers j b z ∨ (j = 2 ∧ L.Confined ∧ L.Answers 1 b z)

end Lookup

/-- The caller fixes the abstract description for the two columns named
by keys. The test is local to the affected rectangle. -/
structure SearchSpec {R S : Type} (seek : Routine Bit (S × Request) (S × Reply))
    (keys : Keys) (L : Lookup R) (rep : S → Prop) : Prop where
  correct : ∀ s, rep s → ∀ j, j ≤ 2 → ∀ ban : Bool × ℕ,
    let z := seek.run (s,keys,j,ban)
    rep z.1.1 ∧ L.Verified j ban z.1.2

end GMP.Panels.Dispatch
