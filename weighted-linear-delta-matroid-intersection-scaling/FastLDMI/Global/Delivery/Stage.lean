import FastLDMI.Global.Delivery.Budget

/-! # A sparse core call and additive interval outputs -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}

structure Stage (V K : Type) where
  active : Finset V
  order : Bool → V → ℤ
  keys : List V
  bands : List (Heavy.Band V K)
  core : (V → K) → Pulse (Heavy.Signal V K)

abbrev Pack (V K : Type) := List (Stage V K)

namespace Stage

variable (s : Stage V K)

def width := 1 + s.keys.length + s.bands.length

def span (s : Stage V K) (i : V) := i ∈ s.active ∧ i ∉ s.keys

def covers (s : Stage V K) (d : Heavy.Band V K) (i : V) :=
  d.lo ≤ s.order d.priority i ∧ s.order d.priority i ≤ d.hi

def belongs (s : Stage V K) (d : Heavy.Band V K) (i : V) :=
  decide (d.lo ≤ s.order d.priority i ∧ s.order d.priority i ≤ d.hi)

def test : Pressure.Test V :=
  ⟨span s,fun L i => ∃ d ∈ s.bands, d.bucket = L ∧ s.covers d i⟩

def lift (A : Matrix V W K) (d : Heavy.Band V K) : Shot V W K :=
  (d,fun j => (s.core (A.col j)).val.2 d.key)

def emit (A : Matrix V W K) := s.bands.map (s.lift A)

def image (A : Matrix V W K) : Matrix V W K :=
  Matrix.of fun i j =>
    if i ∈ s.keys then (s.core (A.col j)).val.1 i
    else if i ∈ s.active then A i j + effects ((s.emit A).map (term s.active)) j i
    else A i j

end Stage

structure Cheap (γ : ℕ) (buckets : Finset ℕ) (s : Stage V K) : Prop where
  runs : ∀ x, (s.core x).time ≤ γ * s.width
  labels : ∀ d ∈ s.bands, d.bucket ∈ buckets
  count : ∀ L, (s.bands.filter fun d => d.bucket == L).length ≤ γ * L
  tall : ∀ i, s.span i → (s.bands.filter fun d => s.belongs d i).length ≤ γ
  support : ∀ d ∈ s.bands, ∀ i, s.span i → d.coeff i ≠ 0 → s.covers d i
  direct : ∀ x y : V → K, (∀ i ∈ s.keys, x i = y i) →
    (∀ i ∈ s.keys, (s.core x).val.1 i = (s.core y).val.1 i) ∧
    (∀ d ∈ s.bands, (s.core x).val.2 d.key = (s.core y).val.2 d.key)

end
end FastLDMI.Global.Delivery
