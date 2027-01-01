import FastLDMI.Window.Cutoff
import FastLDMI.Window.Stable

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D E : Data V K} {s : State V K} {M : Model D}
  {i j k y t : V} {a b : Option V} {m n : ℕ}
  {f : V → K} {P : Finset V} {T : V → Finset V}

/-!
# From one positive interval to the next scan

`E` is the table at the right endpoint in the old coordinates.
`D` has undone all expiring stars. A star that stays present offers
the pair of its old active and its designated passive coordinate.
-/

structure Trace (V : Type) where
  stamp : V → ℕ
  via : V → Option V
  target : V → V

namespace Trace
variable (z : Trace V)

def rank : Option V → ℕ
  | none => 1
  | some i => z.stamp i

abbrev on (i : V) := 0 < z.stamp i

def row (E : Data V K) (y : V) : Option V → K
  | none => E.c y
  | some i => -E.B i y

def read (E : Data V K) (f : V → K) (i t : V) :=
  if z.on i then (if i = t then 1 else 0) + (if i = E.hub t then f t else 0) else 0

def edge (E : Data V K) (i y : V) := if z.on y then 0 else E.B i y

def roster (E : Data V K) (f : V → K) (T : V → Finset V) : Roster V K :=
  ⟨z.stamp,E.hub,z.read E f,z.edge E,T⟩

def sees (E : Data V K) (y : V) (a : Option V) :=
  0 < z.rank a ∧ row E y a ≠ 0 ∧ ∀ b, 0 < z.rank b → row E y b ≠ 0 → z.rank a ≤ z.rank b

structure Ordered (E : Data V K) : Prop where
  real : ∀ i, z.on i → 1 < z.stamp i
  unique : ∀ i j, z.on i → z.stamp i = z.stamp j → i = j
  assigned : ∀ i, z.on i → E.hub (z.target i) = E.hub i
  passive : ∀ i, z.on i → ¬z.on (z.target i)
  cell : ∀ i, z.on i → E.hub i = i ∨ E.hub i = z.target i
  earlier : ∀ i, z.on i → ∀ j, z.on j → E.hub j = E.hub i → z.rank (z.via i) < z.stamp j
  links : ∀ i, z.on i → z.sees E (z.target i) (z.via i)

structure Opens (E D : Data V K) (f : V → K) : Prop where
  proper : Proper E
  lifted : Proper D
  source : D.c = E.c
  quiet : ∀ i t y, z.on i → E.hub y = E.hub i → ¬z.on t → ¬z.on y → E.B t y = 0
  single : ∀ i y, z.on i → E.hub y = E.hub i → f y ≠ 0 → E.hub i = i
  shear : ∀ i, f i ≠ 0 → E.hub i ≠ i ∧ ¬z.on i
  factor : ∀ t y, E.hub t ≠ E.hub y →
    D.B t y = E.B t y + f t * E.B (E.hub t) y + D.B t (E.hub y) * f y

structure Offered (E D : Data V K) (f : V → K) (T : V → Finset V) : Prop where
  owned : ∀ i, z.on i → ∀ y ∈ T i, E.hub y = E.hub i
  only : ∀ i, z.on i → ∀ y ∈ T i, z.on y → y = i
  demo : ∀ i, z.on i → (z.roster E f T).pass D i (z.via i)

end Trace

end
end FastLDMI.Gliding
