import FastLDMI.Window.Copies

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

/-!
# Old active coordinates and the offers made at their ranks

`factor` is the equality between the contact with a released axis
and its projection, up to the old active coordinate of that block.
It is needed only on the axes offered for that particular rank.
-/

structure Roster (V K : Type) where
  stamp : V → ℕ
  root : V → V
  read : V → V → K
  edge : V → V → K
  grant : V → Finset V

namespace Roster

def rank (R : Roster V K) : Option V → ℕ
  | none => 1
  | some i => R.stamp i

def active (R : Roster V K) (i : V) := 0 < R.stamp i

def border (R : Roster V K) (D : Data V K) : Option V → (V → K)
  | none => D.c
  | some i => R.edge i

def before (R : Roster V K) (i : V) (k : ℕ) :=
  ∀ j, R.active j → R.root j = R.root i → k < R.stamp j

def within (R : Roster V K) (D : Data V K) (i : V) (d : Finset V) :=
  ∀ t ∈ twins d, pointer D.hub t ∈ R.grant i

def pass (R : Roster V K) (D : Data V K) (i : V) (a : Option V) :=
  ∃ d, R.within D i d ∧ Complete (duplicate D.hub D.B (R.read i) (R.border D a)) d

structure Ready (R : Roster V K) (D : Data V K) : Prop where
  alt : Alt D.B
  real : ∀ i, R.active i → 1 < R.stamp i
  key : ∀ i j, R.active i → R.stamp i = R.stamp j → i = j
  locality : ∀ i, R.active i → ∀ y ∈ R.grant i, R.root y = R.root i
  assigned : ∀ i, R.active i → ∀ y ∈ R.grant i, ∀ j, j ≠ i → R.read j y = 0
  factor : ∀ i, R.active i → ∀ y ∈ R.grant i, ∀ t, R.root t ≠ R.root i →
    D.B t y = (∑ j, R.read j t * R.edge j y) + D.B t i * R.read i y
  witness : ∀ i, R.active i → ∃ a, 0 < R.rank a ∧ R.before i (R.rank a) ∧ R.pass D i a

def cold (R : Roster V K) (D : Data V K) (u : V ⊕ V → K) :=
  ∀ i, place D (R.read i) ⬝ᵥ u = 0

def earlier (R : Roster V K) (D : Data V K) (d : Finset V) (k : ℕ) :=
  ∀ t ∈ twins d, ∃ j, R.active j ∧ R.stamp j ≤ k ∧ pointer D.hub t ∈ R.grant j

structure Reached (R : Roster V K) (D : Data V K) (P : Finset V) (i : V) (d : Finset V) :
    Prop where
  subset : d ⊆ P
  covers : R.earlier D d (R.stamp i)
  trail : Trail (table D) (R.cold D) (twins d) (place D D.c) (place D (R.read i))

def Enabled (R : Roster V K) (P : Finset V) (k : ℕ) :=
  ∀ j, R.active j → R.stamp j ≤ k → R.grant j ⊆ P

end Roster

end
end FastLDMI.Gliding
