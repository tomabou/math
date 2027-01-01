import FastLDMI.Arms.Signal

/-! # Ordered one-source problem at a single branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]


/-- One positive length child contributes a hub and zero or more ordered
arms. Every old hub is a live coordinate. Heights on non-hubs start at
one, leaving zero for the empty choice. -/
structure Slots (V : Type) where
  hub : V → V
  usable : Finset V
  height : V → ℕ

namespace Slots
variable {s : Slots V}

structure Valid (s : Slots V) : Prop where
  fixed : ∀ i, s.hub (s.hub i) = s.hub i
  center : ∀ i, s.hub i ∈ s.usable
  zero : ∀ i ∈ s.usable, s.height i = 0 ↔ i = s.hub i
  packed : ∀ i ∈ s.usable, ∀ k < s.height i,
    ∃ j ∈ s.usable, s.hub j = s.hub i ∧ s.height j = k

def Ordered (s : Slots V) :=
  ∀ i ∈ s.usable, ∀ j ∈ s.usable, s.hub i = s.hub j → s.height i = s.height j → i = j

def Allowed (s : Slots V) (d : Finset V) :=
  d ⊆ s.usable ∧ Port.Distinct s.hub d

def Beyond (s : Slots V) (d e : Finset V) :=
  ∀ i ∈ d, ∃ j ∈ e, s.hub j = s.hub i ∧ (j = i ∨ s.height i < s.height j)

def pair (s : Slots V) (B : Matrix V V K) :=
  B.submatrix (Star.pointer s.hub) (Star.pointer s.hub)

def Success (s : Slots V) (B : Matrix V V K) (f : V → K) (d : Finset V) (y : V → K) :=
  KernelTest (s.pair B) (d.disjSum d) (f ∘ Star.pointer s.hub) (y ∘ Star.pointer s.hub)

/-- No nonempty neutral support. Only inter-child contacts are read. -/
structure Pure (s : Slots V) (B : Matrix V V K) : Prop extends s.Valid where
  alt : Alt B
  off : ∀ i j, s.hub i = s.hub j → B i j = 0
  strict : ∀ d, s.Allowed d → Reg (s.pair B) (d.disjSum d) → d = ∅

end Slots

/-- The coordinates of a row family on its live labels can be prescribed
independently. No inverse is supplied to any of the algorithms. -/
def Free (E : Matrix V V K) (s : Finset V) :=
  ∀ y : V → K, ∃ r : V → K, ∀ i ∈ s, E i ⬝ᵥ r = y i

/-- Semantics of the result of a single branch calculation. The vectors refer
to the child basis before the application of the physical hub. -/
structure Record (V K : Type) where
  indices : Finset V
  height : V → ℕ
  vector : Matrix V V K
  pick : V → Finset V

namespace Record

def higher (u : Record V K) (i : V) (y : V → K) :=
  ∃ j ∈ u.indices, u.height i < u.height j ∧ y ⬝ᵥ u.vector j ≠ 0

/-- The designated coordinate k will hold the empty response at the top of
the branch. All other returned choices must be nonempty. -/
structure Correct (u : Record V K) (k : V) (s : Slots V) (B : Matrix V V K) (f : V → K) :
    Prop where
  spare : k ∉ u.indices
  pos : ∀ i ∈ u.indices, 0 < u.height i
  packed : ∀ i ∈ u.indices, ∀ v, 0 < v → v < u.height i →
    ∃ j ∈ u.indices, u.height j = v
  free : Free u.vector u.indices
  supp : ∀ i ∈ u.indices, Supp s.usable (u.vector i)
  orth : ∀ i ∈ u.indices, f ⬝ᵥ u.vector i = 0
  legal : ∀ i ∈ u.indices, s.Allowed (u.pick i)
  used : ∀ i ∈ u.indices, u.pick i ≠ ∅
  covers : ∀ d, s.Allowed d → ∀ y, s.Success B f d y →
    ∃ i ∈ u.indices, y ⬝ᵥ u.vector i ≠ 0
  leading : ∀ i ∈ u.indices, ∀ y, ¬u.higher i y →
    (s.Success B f (u.pick i) y ↔ y ⬝ᵥ u.vector i ≠ 0)
  strict : ∀ i ∈ u.indices, ∀ d, s.Allowed d → s.Beyond (u.pick i) d → d ≠ u.pick i →
    ∀ y, s.Success B f d y → u.higher i y

end Record

end
end FastLDMI.Global.Finder
