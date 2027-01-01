import FastLDMI.Global.Finder.RequestCore

/-! # Permitted buckets, source ranges and full local correctness -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {a l : ℤ} {n b γ L : ℕ} {v : Axis V}

variable {u : Record V K} {m : Machine V K}

def Band.contains (w : Band V K) (s : Slots V) (q : V → ℤ) (i : V) :=
  decide (w.lo ≤ (if w.priority then (s.height i:ℤ) else q i) ∧
    (if w.priority then (s.height i:ℤ) else q i) ≤ w.hi)

def affected (m : Machine V K) (s : Slots V) (q : V → ℤ) (L : ℕ) (i : V) :=
  ∃ w ∈ m.bands, w.bucket = L ∧ w.hit s q i

structure Intervals (s : Slots V) (q : V → ℤ) (m : Machine V K) (γ : ℕ) : Prop where
  supported : ∀ w ∈ m.bands, ∀ i, i ∉ m.special → w.coeff i ≠ 0 → w.hit s q i
  labels : ∀ w ∈ m.bands, w.bucket ≤ Fintype.card V ∧ ∃ e : ℕ, w.bucket = 2^e
  count : ∀ L, (m.bands.filter fun w => w.bucket == L).length ≤ γ * L
  depth : ∀ i, i ∉ m.special → (m.bands.filter fun w => w.contains s q i).length ≤ γ
  level : ∀ i, i ∉ m.special → m.price i = q i
  stable : ∀ i, i ∉ m.special → ∀ j, j ∉ m.special →
    (m.height i < m.height j ↔ s.height i < s.height j)

structure Issued (k : V) (s : Slots V) (B : Matrix V V K) (f : V → K)
    (h : V) (q : V → ℤ) (a : ℤ) (u : Record V K) (m : Machine V K) (γ : ℕ) : Prop
    extends Exact k s B f q a u m.price, Intervals s q m γ where
  ranks : m.height = u.height
  expand : ∀ i, i ≠ k → (m.lookup i).Ensures (· = u.pick i) (γ * Fintype.card V * side s h)
  compact : ∃ p src, Core k p s f h u m src γ

end Heavy

end
end FastLDMI.Global.Finder
